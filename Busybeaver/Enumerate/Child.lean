/-
A definition of an order for turing machines.
-/
import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability
import Busybeaver.Problem
import Busybeaver.Transition

namespace TM.Table.Machine

def is_child (M M': Machine l s): Prop :=
  ∀ lab sym, M'.get lab sym = .halt ∨ M'.get lab sym = M.get lab sym

notation M' " ≤c " M => is_child M M'

namespace is_child

instance decidable: DecidableRel (α:=Machine l s) is_child := fun _ _ =>
  Fintype.decidableForallFintype

instance isTrans: IsTrans (Machine l s) is_child where
  trans _ _ _ hA hB lab sym :=
    match hB lab sym with
    | .inl h => .inl h
    | .inr h => (hA lab sym).imp (fun h' => h.trans h') (fun h' => h.trans h')

variable {M M': Machine l s}

@[simp]
lemma refl: M ≤c M := fun _ _ => .inr rfl

lemma step (h: M ≤c M') (hM: A -[M]-> B): A -[M']-> B := by
  obtain ⟨sym, dir, hdef, hB⟩ := Machine.step.some_rev hM
  rcases h A.state A.tape.head with hMM | hMM
  · rw [hdef] at hMM; cases hMM
  · exact Machine.step.some' (hMM.symm.trans hdef) rfl hB

lemma parent_step (h: M ≤c M') (hM': A -[M']-> B): (A -[M]-> B) ∨ M.LastState A := by
  obtain ⟨sym, dir, hdef, hB⟩ := Machine.step.some_rev hM'
  rcases h A.state A.tape.head with hAs | hAs
  · exact .inr (by simp [Machine.LastState, hAs])
  · exact .inl (Machine.step.some' (hAs.trans hdef) rfl hB)

lemma multistep (h: M ≤c M') (hM: A -[M]{n}-> B): A -[M']{n}-> B := by
  induction hM with
  | refl => exact .refl
  | succ hAB _ ih => exact .succ (h.step hAB) ih

lemma parent_multistep (h: M ≤c M') (hM': A -[M']{n}-> B): M.halts A ∨ (A -[M]{n}-> B) := by
  induction hM' with
  | refl => exact .inr .refl
  | succ hAB _ ih =>
    rcases h.parent_step hAB with hAB | hLast
    · exact ih.imp (·.mono (.single hAB)) (.succ hAB)
    · exact .inl ⟨0, _, hLast, .refl⟩

lemma halt_of_halt_parent (h: M ≤c M') (hM: ¬M.halts default): ¬M'.halts default :=
  fun ⟨n, C, hCl, hCr⟩ => hM <|
    match h.parent_multistep hCr with
    | .inl hh => hh
    | .inr hC' => ⟨n, C, by
        simp only [Machine.LastState] at hCl ⊢
        rcases h C.state C.tape.head with hC | hC <;> simp_all, hC'⟩

lemma halt_trans_sub (h: M ≤c M'): M'.halting_trans ⊆ M.halting_trans := fun ⟨sym, lab⟩ hS => by
  simp only [Machine.halting_trans, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  rcases h sym lab with h' | h'
  · exact h'
  · exact h'.trans hS

lemma ne_halt_trans_ssub (h: M ≤c M') (h': M ≠ M'): M'.halting_trans ⊂ M.halting_trans :=
  ssubset_of_subset_not_subset (halt_trans_sub h) fun hM => h' <| by
    ext lab sym
    rcases h lab sym with hsl | hsl
    · have hmem : (lab, sym) ∈ M'.halting_trans :=
        hM (by simp [Machine.halting_trans, hsl])
      simp only [Machine.halting_trans, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hsl.trans hmem.symm
    · exact hsl

lemma ne_exists_halt_trans (h: M ≤c M') (h': M ≠ M'):
    ∃sym lab sym' dir lab', M.get sym lab = .halt ∧ M'.get sym lab = .next sym' dir lab' := by
  obtain ⟨⟨sym, lab⟩, h1, h2⟩ := Finset.exists_of_ssubset (ne_halt_trans_ssub h h')
  simp only [Machine.halting_trans, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  cases hM' : M'.get sym lab with
  | halt => exact absurd hM' h2
  | next sym' dir lab' => exact ⟨sym, lab, sym', dir, lab', h1, hM'⟩

end is_child

noncomputable def terminating_children (M: Machine l s): Finset (Terminating l s) :=
  Finset.univ.filter (λ M' ↦ M ≤c M'.M)

namespace terminating_children

variable {M: Machine l s}

lemma zero_transitions (hM: M.n_halting_trans = 0): terminating_children M = ∅ :=
  Finset.eq_empty_of_forall_notMem fun M' hM' => by
    simp only [terminating_children, Finset.mem_filter, Finset.mem_univ, true_and] at hM'
    exact hM'.halt_of_halt_parent (Machine.halting_trans.eq_zero_nonhalts hM) ⟨M'.n, M'.terminates⟩

lemma one_transition (hMt: M.halts_in n default) (hM: M.n_halting_trans = 1): terminating_children M = {⟨M, n, hMt⟩} := by
  ext ⟨M', n', t'⟩
  simp only [terminating_children, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Terminating.mk.injEq]
  refine ⟨fun hM' => ?_, fun ⟨h1, _⟩ => h1 ▸ is_child.refl⟩
  have heq : M' = M := by
    by_contra neq
    have hlt : M'.n_halting_trans < 1 := hM ▸ Finset.card_lt_card (is_child.ne_halt_trans_ssub hM' (Ne.symm neq))
    exact Machine.halting_trans.eq_zero_nonhalts (Nat.lt_one_iff.mp hlt) ⟨n', t'⟩
  subst heq
  exact ⟨rfl, Machine.halts_in.deterministic t' hMt⟩

/-
If two TMs have different next statements, their terminating_children are disjoint.
-/
lemma disjoint_of_different_transition
    (hMM': M.get lab sym ≠ M'.get lab sym)
    (hM: M.get lab sym ≠ .halt)
    (hM': M'.get lab sym ≠ .halt): Disjoint (terminating_children M) (terminating_children M') := by
  rw [Finset.disjoint_iff_inter_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro M₀ hM₀
  simp only [Finset.mem_inter, terminating_children, Finset.mem_filter, Finset.mem_univ, true_and] at hM₀
  have h1 := (hM₀.1 lab sym).resolve_left hM
  have h2 := (hM₀.2 lab sym).resolve_left hM'
  exact hMM' (h1.trans h2.symm)
