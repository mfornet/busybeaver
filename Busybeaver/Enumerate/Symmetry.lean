/-
Symmetries are the swap of left and right in the TM

M and M.symm are obviously equi-halting.
-/
import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability
import Busybeaver.Enumerate.Basic

def Turing.Tape.reverse [Inhabited Γ] (T: Turing.Tape Γ): Turing.Tape Γ := {T with left := T.right, right := T.left}

namespace Turing.Tape.reverse

variable [Inhabited Γ] {T: Turing.Tape Γ}

@[simp]
lemma symm: T.reverse.reverse = T := rfl

@[simp]
lemma move: T.reverse.move dir = (T.move dir.other).reverse := by
  cases dir <;> rfl

@[simp]
lemma move' (h: dir' = dir.other): T.reverse.move dir = (T.move dir').reverse :=
  h ▸ move

@[simp]
lemma write: T.reverse.write sym = (T.write sym).reverse := rfl

@[simp]
lemma head: T.reverse.head = T.head := rfl

@[simp]
lemma eqv: T.reverse = T'.reverse ↔ T = T' :=
  ⟨fun h => by simpa only [symm] using congrArg reverse h, congrArg reverse⟩

@[simp]
lemma default: Turing.Tape.reverse (Γ:=Γ) default = default := rfl

end Turing.Tape.reverse

namespace TM.Table.Machine

variable {M: Machine l s}

def symm (M: Machine l s): Machine l s :=
  M.map <| λ _ ↦ λ
    | .halt => .halt
    | .next sym dir nlab => .next sym dir.other nlab

namespace symm

@[simp]
lemma involutive: Function.Involutive (α:=Machine l s) Machine.symm := fun x => by
  ext lab sym
  simp only [symm, Machine.map_get]
  cases x.get lab sym <;> simp

def config_reverse (C: Config l s): Config l s := ⟨C.state, C.tape.reverse⟩

lemma config_rev.inv: Function.Involutive (α:=Config l s) config_reverse := fun _ => rfl

lemma config_reverse.default: config_reverse (l:=l) (s:=s) default = default := rfl

lemma single (h: A -[M]-> B): config_reverse A -[M.symm]-> config_reverse B := by
  obtain ⟨sym, dir, hAB, hBtape⟩ := Machine.step.some_rev h
  exact Machine.step.some' (sym' := sym) (dir := dir.other) (by simp [symm, hAB]) rfl (by simp [hBtape])

instance transformation: @Transformation l s config_reverse symm where
  fCinv := config_rev.inv
  fMinv := symm.involutive
  simulate := single

lemma equiv: (M, ⟨q, default⟩) =H (M.symm, ⟨q, default⟩) :=
  Transformation.equi_halts (fC := config_reverse) (fM := symm)

lemma same_runtime (hM: M.halts_in n C): M.symm.halts_in n (config_reverse C) :=
  Transformation.same_halt_time hM

noncomputable def GoingTo (l s : ℕ) (dir: Turing.Dir) :=
  Finset.univ (α:=Terminating l s) |>.filter (λ M ↦ ∃ sym nlab, M.M.get default default = .next sym dir nlab)

noncomputable def DirectHalts (l s: ℕ) :=
  Finset.univ (α:=Terminating l s) |>.filter (λ M ↦ M.M.get default default = .halt)

lemma right_eq_left: Busybeaver' l s (GoingTo l s .right) = Busybeaver' l s (GoingTo l s .left) := by
  apply symm.transformation.same_busybeaver' symm.config_reverse.default
  ext M
  simp only [GoingTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨sym, nlab, h⟩ => ⟨symm.transformation.lift_terminating symm.config_reverse.default M,
    ⟨sym, nlab, by simp only [Transformation.lift_terminating, Machine.symm, Machine.map_get, h, Turing.Dir.other]⟩,
    by cases M; simp only [Transformation.lift_terminating, Terminating.mk.injEq, and_true]; exact symm.involutive _⟩,
   fun ⟨M', ⟨sym, nlab, hsym⟩, hM'⟩ =>
    ⟨sym, nlab, by rw [← hM']; simp only [Transformation.lift_terminating, Machine.symm, Machine.map_get, hsym, Turing.Dir.other]⟩⟩

theorem univ_eq_union: Finset.univ = (GoingTo l s .right) ∪ (GoingTo l s .left) ∪ (DirectHalts l s) := by
  ext M
  simp only [Finset.mem_univ, Finset.mem_union, GoingTo, DirectHalts, Finset.mem_filter, true_and,
    true_iff]
  cases M.M.get default default with
  | halt => exact .inr rfl
  | next sym dir nlab => cases dir <;> [exact .inl (.inr ⟨sym, nlab, rfl⟩); exact .inl (.inl ⟨sym, nlab, rfl⟩)]

/-
To compute the busy beaver, it is enough to only consider machine going to the right
-/
theorem only_right: Busybeaver l s = Busybeaver' l s (GoingTo l s .right) := by
  unfold Busybeaver
  rw [univ_eq_union]
  have hzero : Busybeaver' l s (DirectHalts l s) = 0 :=
    Nat.eq_zero_of_le_zero <| Busybeaver'.upper_bound fun ⟨M, n, term⟩ hHalts => by
      simp only [DirectHalts, Finset.mem_filter, Finset.mem_univ, true_and] at hHalts
      exact Nat.le_of_eq <| term.deterministic ⟨default, by simp only [LastState, Option.isNone_iff_eq_none, Machine.step.none]; exact hHalts, .refl⟩
  simp [right_eq_left, hzero]

end Machine.symm
