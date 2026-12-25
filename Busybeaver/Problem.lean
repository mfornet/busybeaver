/-
Definition and lemmas about the Busy beaver problem
-/
import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability
namespace TM

open TM.Table

variable {M: Machine l s}

structure Terminating (l s: ℕ) where
  M: Machine l s
  n: ℕ
  terminates: M.halts_in n default
deriving DecidableEq

instance Machine.canLiftTerminating: CanLift (Machine l s) {T : Terminating l s // T.n = n } (λ M ↦ M.val.M) (λ M ↦ M.halts_in n default) where
  prf M hM := ⟨⟨⟨M, n, hM⟩, rfl⟩, rfl⟩

noncomputable instance Terminating.fintype: Fintype (Terminating l s) :=
  Fintype.ofInjective Terminating.M fun ⟨_, _, At⟩ ⟨_, _, Bt⟩ hABM => by
    subst hABM; cases Machine.halts_in.deterministic At Bt; rfl

instance Terminating.inhabited: Inhabited (Terminating l s) :=
  ⟨default, 0, default, by simp [Machine.LastState], .refl⟩

def Busybeaver' (l s: ℕ) (S: Finset (Terminating l s)): ℕ :=
  S.image Terminating.n |>.fold max 0 id

namespace Busybeaver'

lemma max {M: Terminating l s} {S: Finset (Terminating l s)} (hM: M ∈ S) : M.n ≤ Busybeaver' l s S := by
  unfold Busybeaver'
  induction S using Finset.induction with
  | empty => cases hM
  | insert M' S' hM' IH =>
    simp only [Finset.image_insert, Finset.fold_insert_idem, id_eq]
    rcases Finset.mem_insert.mp hM with rfl | hM
    · exact Nat.le_max_left _ _
    · exact (IH hM).trans (Nat.le_max_right _ _)

lemma cons {M: Terminating l s} (hM: M ∉ S): Busybeaver' l s (Finset.cons M S hM) = Max.max M.n (Busybeaver' l s S) := by
  simp [Busybeaver']

@[simp]
lemma empty: Busybeaver' l s ∅ = 0 := rfl

@[simp]
lemma singleton {M: Terminating l s}: Busybeaver' l s {M} = M.n := by
  simp [Busybeaver']

@[simp]
lemma insert {M: Terminating l s}: Busybeaver' l s (insert M S) = Max.max M.n (Busybeaver' l s S) := by
  by_cases hM : M ∈ S
  · rw [Finset.insert_eq_of_mem hM, Nat.max_eq_right (Busybeaver'.max hM)]
  · rw [← Finset.cons_eq_insert M S hM]; exact cons hM

lemma get (h: S.Nonempty): ∃M ∈ S, M.n = Busybeaver' l s S := by
  induction h using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, singleton.symm⟩
  | cons M' S' hM' _ ex =>
    obtain ⟨MS, hMSin, hMSmax⟩ := ex
    rw [cons hM', ← hMSmax]
    rcases le_total M'.n MS.n with hle | hle
    · exact ⟨MS, Finset.mem_cons.mpr (.inr hMSin), (Nat.max_eq_right hle).symm⟩
    · exact ⟨M', Finset.mem_cons_self _ _, (Nat.max_eq_left hle).symm⟩

@[simp]
lemma union_max : Busybeaver' l s (S ∪ S') = Max.max (Busybeaver' l s S) (Busybeaver' l s S') := by
  induction S' using Finset.induction with
  | empty => simp
  | insert A S' _ IH =>
    rw [Finset.union_insert, insert, insert, IH, Nat.max_left_comm]

lemma union_left : Busybeaver' l s S ≤ Busybeaver' l s (S ∪ S') := by simp

lemma union_right : Busybeaver' l s S' ≤ Busybeaver' l s (S ∪ S') := by simp

/-
If S can be "embedded" in S' in terms of termination, then the busybeaver' function on these sets is
monotonic.
-/
lemma fold_into {S S': Finset (Terminating l s)} (h: ∀M ∈ S, ∃M' ∈ S', M.n = M'.n): Busybeaver' l s S ≤ Busybeaver' l s S' := by
  induction S using Finset.induction with
  | empty => exact Nat.zero_le _
  | insert A S _ IH =>
    rw [insert]
    obtain ⟨M', hM', hM'A⟩ := h A (Finset.mem_insert_self _ _)
    exact max_le (hM'A ▸ Busybeaver'.max hM') (IH fun M hM => h M (Finset.mem_insert_of_mem hM))

lemma biject_fold {S S': Finset (Terminating l s)} (hS: ∀M ∈ S, ∃M' ∈ S', M.n = M'.n) (hS': ∀M' ∈ S', ∃M ∈ S, M'.n = M.n):
    Busybeaver' l s S = Busybeaver' l s S' :=
  Nat.le_antisymm (fold_into hS) (fold_into hS')

lemma mono (hS: S ⊆ S') : Busybeaver' l s S ≤ Busybeaver' l s S' :=
  fold_into fun M hM => ⟨M, hS hM, rfl⟩

lemma upper_bound (hS: ∀ M ∈ S, M.n ≤ n): Busybeaver' l s S ≤ n := by
  induction S using Finset.induction with
  | empty => exact Nat.zero_le _
  | insert A S _ IH =>
    rw [insert]
    exact max_le (hS A (Finset.mem_insert_self _ _)) (IH fun M hM => hS M (Finset.mem_insert_of_mem hM))

lemma upper_bound_of_lt (hS: ∀M ∈ S, M.n < n) (hn: 0 < n): Busybeaver' l s S < n := by
  induction S using Finset.induction with
  | empty => exact hn
  | insert A S _ IH =>
    rw [insert]
    exact max_lt (hS A (Finset.mem_insert_self _ _)) (IH fun M hM => hS M (Finset.mem_insert_of_mem hM))

/-
Tiny lemma to show that is all the machines in a set have the same halting time then it is easy to
compute the Busybeaver' function
-/
lemma eq_of_all_eq (hSn: S.Nonempty) (hSa: ∀ M ∈ S, M.n = n) : Busybeaver' l s S = n :=
  Nat.le_antisymm (upper_bound fun M hM => (hSa M hM).le)
    (let ⟨M, hM⟩ := hSn; hSa M hM ▸ Busybeaver'.max hM)

lemma fold_max_eq_fold_union {S: Finset (Finset (Terminating l s))}: Finset.fold Max.max 0 (Busybeaver' l
s) S = Busybeaver' l s (Finset.fold Max.max ∅ id S) := by
  induction S using Finset.induction with
  | empty => rfl
  | insert _ _ _ IH => simp [IH]

end Busybeaver'

-- Main definition of the busy beaver function in terms of number of labels and states
noncomputable def Busybeaver (l s: ℕ) := Busybeaver' l s Finset.univ

namespace Busybeaver

/--
Any terminating machine runs for at most BB(l,s) steps
-/
lemma max {M: Terminating l s}: M.n ≤ Busybeaver l s :=
  Busybeaver'.max (Finset.mem_univ M)

lemma max' {M: Machine l s} (hM: M.halts_in n default): n ≤ Busybeaver l s :=
  @max l s { M := M, n := n, terminates := hM }

/--
If a machine runs for more than BB(l,s) steps, then it does not terminate
-/
lemma not_halts {M: Machine l s} (hM: default -[M]{k}-> B) (hk: Busybeaver l s < k): ¬(M.halts default) := by
  rintro ⟨n, hn⟩
  exact (Nat.not_lt_of_ge (hn.within hM |>.trans (@max l s ⟨M, n, hn⟩))) hk

/-
There exists a busy beaver machine
-/
lemma get_max: ∃(M: Terminating l s), M.n = Busybeaver l s := by
  obtain ⟨M, _, hM⟩ := Busybeaver'.get (l:=l) (s:=s) (S:=Finset.univ) Finset.univ_nonempty
  exact ⟨M, hM⟩

/-
If we can prove that any machine running for more than n steps does not halt, then the busy beaver
number is smaller than that
-/
lemma upper_bound (h: ∀(M: Machine l s), (∃ B, (default -[M]{n}-> B)) → ¬(M.halts default)):
    Busybeaver l s < n := by
  obtain ⟨Mm, hMm⟩ := get_max (l := l) (s := s)
  by_contra hM
  exact h Mm.M (Mm.terminates.split (hMm.symm ▸ Nat.le_of_not_lt hM)) ⟨Mm.n, Mm.terminates⟩

end Busybeaver
