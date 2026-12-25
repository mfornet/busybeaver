import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability
import Busybeaver.Problem

open TM.Table

namespace TM.Table.Machine

variable {M: Machine l s}

def swap [DecidableEq α] (q q': α) (lab: α): α :=
  if lab = q then q' else if lab = q' then q else lab

namespace swap

variable [DecidableEq α] {q q' lab: α}

@[simp]
lemma id: swap q q q' = q' := by
  simp only [swap]; split_ifs with h
  · exact h.symm
  · rfl

@[simp]
lemma left: swap q q' q = q' := by simp [swap]

@[simp]
lemma right: swap q q' q' = q := by
  simp only [swap]; split_ifs with h
  · exact h
  · rfl

@[simp]
lemma swap_swap: swap q q' (swap q q' lab) = lab := by
  unfold swap; split_ifs <;> simp_all

lemma involutive: Function.Involutive (swap q q') := fun _ => swap_swap

@[simp]
lemma left_eq: swap q q' lab = q ↔ lab = q' := by
  unfold swap; split_ifs with h1 h2
  · exact ⟨fun h => h1.trans h.symm, fun h => h1.symm.trans h |>.symm⟩
  · exact iff_of_true rfl h2
  · exact iff_of_false h1 h2

@[simp]
lemma right_eq: swap q q' lab = q' ↔ lab = q := by
  unfold swap; split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact ⟨fun h => absurd (h2.trans h.symm) h1, fun h => absurd h h1⟩
  · exact iff_of_false h2 h1

@[simp]
lemma ne (hq: lab ≠ q) (hq': lab ≠ q'): swap q q' lab = lab := by
  simp [swap, hq, hq']

end swap

def equi_halts (α β: (Machine l s × Config l s)): Prop := α.1.halts α.2 ↔ β.1.halts β.2
notation α " =H " β => equi_halts α β

namespace equi_halts

lemma refl: A =H A := Iff.rfl

lemma trans (h₁: A =H B) (h₂: B =H C): A =H C := Iff.trans h₁ h₂

instance: IsTrans (Machine l s × Config l s) (· =H ·) where
  trans _ _ _ := trans

lemma comm (h: A =H B): B =H A := h.symm

lemma mono (hM: A -[M]{n}-> B): (M, A) =H (M, B) :=
  ⟨halts.tail hM, halts.mono hM⟩

lemma decider (hMM': (M, C) =H (M', C')): (M.halts C ∨ ¬M.halts C) ↔ (M'.halts C' ∨ ¬M'.halts C') := by
  rw [show M.halts C ↔ M'.halts C' from hMM']

end equi_halts

class Transformation (fC: Config l s → Config l s) (fM: Machine l s → Machine l s) where
  fCinv : Function.Involutive fC
  fMinv : Function.Involutive fM

  simulate {M A B} : (A -[M]-> B) → (fC A -[fM M]-> fC B)

namespace Transformation

lemma rev [inst: Transformation fC fM] (h: fC A -[fM M]-> fC B): A -[M]-> B := by
  rw [← inst.fCinv A, ← inst.fCinv B, ← inst.fMinv M]
  exact inst.simulate h

lemma lift [inst: Transformation fC fM] (hn: A -[M]{n}-> B): ((fC A) -[fM M]{n}-> (fC B)) := by
  induction hn with
  | refl => exact .refl
  | succ hAB _ ih => exact .succ (inst.simulate hAB) ih

lemma bisimu [inst: Transformation fC fM]: (A -[M]{n}-> B) ↔ ((fC A) -[fM M]{n}-> (fC B)) :=
  ⟨lift, fun h' => by rw [← inst.fCinv A, ← inst.fCinv B, ← inst.fMinv M]; exact lift h'⟩

lemma last [inst: Transformation fC fM] (h: M.LastState C): (fM M).LastState (fC C) := by
  simp only [LastState, Option.isNone_iff_eq_none] at h ⊢
  cases hM : (fM M).step (fC C) with
  | none => rfl
  | some C' =>
    have hstep : M.step C = some (fC C') := rev (inst.fCinv C' ▸ hM)
    rw [h] at hstep; cases hstep

lemma same_halt_time [inst: Transformation fC fM] (h: M.halts_in n A): (fM M).halts_in n (fC A) :=
  let ⟨C, CLast, Creach⟩ := h
  ⟨fC C, last CLast, lift Creach⟩

lemma same_halt_time₁ [inst: Transformation fC fM] (h: M.halts_in n A) (hC: C = fC A): (fM M).halts_in n C :=
  hC ▸ same_halt_time h

lemma equi_halts [inst: Transformation fC fM]: (M, q) =H (fM M, fC q) :=
  ⟨fun ⟨n, h⟩ => ⟨n, same_halt_time (fC := fC) (fM := fM) h⟩,
   fun ⟨n, h⟩ => ⟨n, by simpa [inst.fMinv M, inst.fCinv q] using same_halt_time (fC := fC) (fM := fM) h⟩⟩

def lift_terminating (inst: Transformation (l:=l) (s:=s) fC fM) (hfC: fC default = default): Terminating l s → Terminating l s :=
  λ M ↦ {
    M := fM M.M,
    n := M.n,
    terminates := hfC ▸ same_halt_time M.terminates
  }

@[simp]
lemma lift_terminating.halt_steps [inst: Transformation (l:=l) (s:=s) fC fM] {M: Terminating l s}:
(inst.lift_terminating hfC M).n = M.n := rfl

theorem same_busybeaver [inst: Transformation fC fM] {S: Finset (Terminating l s)} (hfC: fC default = default):
    Busybeaver' l s S = Busybeaver' l s (S.image (inst.lift_terminating hfC)) := by
  induction S using Finset.induction with
  | empty => simp
  | insert _ _ _ IH => simp [IH]

lemma same_busybeaver' [inst: Transformation fC fM] {S: Finset (Terminating l s)}
(hfC: fC default = default) (hS': S' = (S.image (inst.lift_terminating hfC))): Busybeaver' l s S = Busybeaver' l s S' :=
  hS' ▸ same_busybeaver hfC

end Transformation
