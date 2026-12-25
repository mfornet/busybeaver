import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability
import Busybeaver.Enumerate.Basic

namespace TM.Table.Machine

variable {M: Machine l s}

def perm (M: Machine l s) (q q': Label l): Machine l s :=
  M.map' <| λ lab sym _ ↦ match M.get (swap q q' lab) sym with
    | .halt => .halt
    | .next sym dir nlab => .next sym dir (swap q q' nlab)

namespace perm

@[simp]
lemma refl: (M.perm q q').perm q q' = M := by
  ext lab sym
  simp only [perm, Machine.map'_get, swap.swap_swap]
  cases M.get lab sym <;> simp

lemma involutive: Function.Involutive (α:=Machine l s) (Machine.perm · q q') := fun _ => refl

lemma single (h: A -[M]-> B): ⟨swap q q' A.state, A.tape⟩ -[M.perm q q']-> ⟨swap q q' B.state, B.tape⟩ := by
  obtain ⟨sym, dir, hdef, hBt⟩ := Machine.step.some_rev h
  exact Machine.step.some' (by simp [perm, hdef]) rfl hBt

instance isTransformation: @Transformation l s (λ C ↦ ⟨swap q q' C.state, C.tape⟩) (Machine.perm · q q') where
  fCinv C := by simp
  fMinv := involutive
  simulate := single

/-
Swapping to states makes an equivalent machine
-/
theorem equiv: (M, ⟨C, T⟩) =H (M.perm q q', ⟨swap q q' C, T⟩) := isTransformation.equi_halts

/-
If the states are non-zero, then the two machines are H-equivalent on the default state
-/
theorem nz_equi (hq: q ≠ default) (hq': q' ≠ default): (M, default) =H (M.perm q q', default) := by
  have heq := equiv (M := M) (q := q) (q' := q') (C := default) (T := default)
  rw [swap.ne hq.symm hq'.symm] at heq
  exact heq
