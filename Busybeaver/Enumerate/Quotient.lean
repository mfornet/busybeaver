/-
We define here the quotient type of turing machines modulo non-zero permutation of
states and symbols.

Following this, there exists a "normal form" for turing machines, where the states and symbols are visited in order.
-/

import Busybeaver.TM.Table
import Busybeaver.Enumerate.Basic
import Busybeaver.Enumerate.Perm
import Busybeaver.Enumerate.Translate

namespace TM.Table.Machine

variable {l s: ℕ}

/--
We use a similar approach as lean's batteries definition for list permutations here.

This will allow to simpler definitions
-/
inductive Isomorph: Machine l s → Machine l s → Prop
| refl M : Isomorph M M
| states L L' M : L ≠ default → L' ≠ default → Isomorph M (M.perm L L')
| symbols S S' M : S ≠ default → S' ≠ default → Isomorph M (M.translated S S')
| trans M₁ M₂ M₃ : Isomorph M₁ M₂ → Isomorph M₂ M₃ → Isomorph M₁ M₃

attribute [refl] Isomorph.refl

notation M " ~m " M' => Isomorph M M'

namespace Isomorph

@[symm]
lemma symm (h: M ~m M'): M' ~m M := by
  induction h with
  | refl => exact refl _
  | states L L' M hL hL' => simpa using states L L' (M.perm L L') hL hL'
  | symbols S S' M hS hS' => simpa using symbols S S' (M.translated S S') hS hS'
  | trans _ _ _ _ _ ih1 ih2 => exact trans _ _ _ ih2 ih1

lemma equi_halts (h: M ~m M'): (M, default) =H (M', default) := by
  induction h with
  | refl => exact equi_halts.refl
  | states _ _ _ hL hL' => exact perm.nz_equi hL hL'
  | symbols _ _ _ hS hS' => exact translated.equi_halts' hS.symm hS'.symm
  | trans _ _ _ _ _ ih1 ih2 => exact equi_halts.trans ih1 ih2

lemma same_halt_time {l s} {M M': Machine l s} (h: M ~m M') (hM: M.halts_in n default): M'.halts_in n default := by
  induction h with
  | refl => exact hM
  | states L L' M hL hL' =>
    exact perm.isTransformation.same_halt_time₁ hM
      (congrArg (Config.mk · default) (swap.ne hL.symm hL'.symm).symm)
  | symbols S S' M hS hS' =>
    exact (translated.transformation hS.symm hS'.symm).same_halt_time₁ hM
      (congrArg (Config.mk default) (by rw [show (default : Config l s).tape = default from rfl, Turing.Tape.translate, Turing.Tape.map_default]))
  | trans _ _ _ _ _ ih1 ih2 => exact ih2 (ih1 hM)

instance setoid: Setoid (Machine l s) where
  r := Isomorph
  iseqv := ⟨refl, symm, fun hx hy => trans _ _ _ hx hy⟩

instance instIsTrans: IsTrans (Machine l s) Isomorph where
  trans := trans

def EqTM (l s: ℕ) := Quotient (α:=Machine l s) setoid

def EqTM.halts (M: EqTM l s): Prop :=
  Quotient.liftOn M (Machine.halts · default) fun _ _ h => propext (equi_halts h)

/--
It is sufficient to consider one TM per isomorphism class to prove that all TMs are decided.
-/
theorem decide {M: Machine l s} (decider: ∀(M': EqTM l s), EqTM.halts M' ∨ ¬(EqTM.halts M')): M.halts default ∨ ¬M.halts default :=
  decider (Quotient.mk setoid M)

end Isomorph

/-
def StateOrderedBetween (M: Machine l s) (A B: Config l s) := ∀ C n k, (A -[M]{n}-> C) ∧ (C -[M]{k}-> B) → A.state ≤ C.state ∧ C.state ≤ B.state

def StateOrdered (M: Machine l s) := ∀B, M.StateOrderedBetween default B

lemma StateOrdered.default_ordered: Machine.StateOrdered (l:=l) (s:=s) default :=
by {
  intro B C n k ⟨hdC, hCB⟩
  have hDef : Machine.LastState (l:=l) (s:=s) default default := by rfl
  unfold Machine.LastState at hDef
  cases hdC <;>
  cases hCB
  <;> {
    try contradiction
    try simp
  }
}

inductive Visits (M: Machine l s): Config l s → Config l s → ℕ → Finset (Label l) → Prop where
| refl C : M.Visits C C 0 {C.state}
| succ A B C n S : (A -[M]-> B) → M.Visits B C n S → M.Visits A C (.succ n) (insert A.state S)

notation A " -[" M "]{" n "}(" S ")-> " B => Machine.Visits M A B n S

namespace Visits

lemma to_multistep (h: A -[M]{n}(S)-> B): A -[M]{n}-> B :=
by induction h with
| refl => exact .refl
| succ A B C n _ hAB _ IH => exact .succ hAB IH

lemma from_multistep (h: A -[M]{n}-> B): ∃S, A -[M]{n}(S)-> B :=
by induction h with
| @refl C => {
  exists {C.state}
  exact refl _
}
| @succ A B C n hAB _ IH => {
  obtain ⟨S, hS⟩ := IH
  exists (insert A.state S)
  apply succ _ _ _ _ _ hAB hS
}

lemma nonempty (h: A -[M]{n}(S)-> B): S.Nonempty :=
by induction h <;> simp

def lifted (M: Machine l s) (hl': l ≤ l'): Machine l' s :=
  λ lab sym ↦ if hl: lab.val < l + 1 then match
    M ⟨lab.val, by {
      obtain ⟨lab, labh⟩ := lab
      simp_all
    }⟩ sym with
  | .halt => .halt
  | .next sym dir lab' => .next sym dir ⟨lab', by {
    obtain ⟨lab', h'⟩ := lab'
    simp
    calc lab'
      _ < l + 1 := h'
      _ ≤ l' + 1 := Nat.add_le_add_right hl' 1
  }⟩
  else
    .halt

end Visits
-/
