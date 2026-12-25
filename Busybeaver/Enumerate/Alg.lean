import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability

import Busybeaver.Transition

import Busybeaver.TM.Table.ClosedSet
import Busybeaver.Enumerate.Child
import Busybeaver.Enumerate.Basic
import Busybeaver.Enumerate.Symmetry
import Busybeaver.Enumerate.Translate
import Busybeaver.Enumerate.Perm
import Busybeaver.Enumerate.Quotient

import Mathlib.Data.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TM.Busybeaver
open TM.Table.Machine TM.Table

variable {M: Machine l s}

private lemma nonHalting_of_right_self {M : Machine l s} {sym : Symbol s}
    (h : M.get 0 0 = .next sym .right 0) : ¬ M.halts default :=
  ClosedSet.nonHalting
    (p := fun C : Config l s => C.state = 0 ∧ C.tape.head = 0 ∧ C.tape.right = default)
    ⟨fun ⟨A, hAs, hAh, hAr⟩ => by
      have hstep : A -[M]-> ⟨0, (A.tape.write sym).move .right⟩ :=
        Machine.step.some' (by rw [hAs, hAh]; exact h) rfl rfl
      refine ⟨⟨⟨0, (A.tape.write sym).move .right⟩, rfl, ?_, ?_⟩, Progress.single hstep⟩
      · simp [Turing.Tape.move, Turing.Tape.write, hAr]; rfl
      · simp [Turing.Tape.move, Turing.Tape.write, hAr]; rfl,
     ⟨⟨default, rfl, rfl, rfl⟩, EvStep.refl⟩⟩

/--
The busybeaver number with only one state is 1.

The numbers are slightly off because of the definitions of the various components.
-/
theorem one_state: Busybeaver 0 s = 0 := by
  rw [symm.only_right]
  refine Nat.eq_zero_of_le_zero (Busybeaver'.upper_bound fun ⟨M, n, term⟩ hM => ?_)
  simp only [symm.GoingTo, Finset.mem_filter, Finset.mem_univ, true_and] at hM
  obtain ⟨sym, nlab, hnlab⟩ := hM
  rw [Fin.fin_one_eq_zero nlab] at hnlab
  exact absurd ⟨n, term⟩ (nonHalting_of_right_self hnlab)

structure BBResult (l s: ℕ) where
  val : ℕ
  undec : Multiset (Machine l s)
deriving DecidableEq

def BBResult.join (t₁ t₂: BBResult l s): BBResult l s := {
  val := Max.max t₁.val t₂.val
  undec := t₁.undec + t₂.undec
}

instance BBResult.join.commutative: Std.Commutative (BBResult.join (l:=l) (s:=s)) :=
⟨fun A B => by simp only [BBResult.join, BBResult.mk.injEq]; exact ⟨Nat.max_comm _ _, add_comm _ _⟩⟩

instance BBResult.join.associative: Std.Associative (BBResult.join (l:=l) (s:=s)) :=
⟨fun A B C => by simp only [BBResult.join, BBResult.mk.injEq]; exact ⟨Nat.max_assoc _ _ _, add_assoc _ _ _⟩⟩

@[simp]
theorem BBResult.join.fold_max [DecidableEq α] {f: α → BBResult l s} {S: Finset α}:
  (Finset.fold BBResult.join B f S).val = Finset.fold Max.max B.val (λ a ↦ f a |>.val) S :=
by induction S using Finset.induction with
| empty => simp_all
| @insert a S' hA IH => simp [Finset.fold_insert hA, join, IH]

instance Multiset.add.associative {α}: Std.Associative (λ (A B: Multiset α) ↦ A + B):=
⟨add_assoc⟩

instance Multiset.add.commutative {α}: Std.Commutative (λ (A B: Multiset α) ↦ A + B):=
⟨add_comm⟩

@[simp]
theorem BBResult.join.fold_join [DecidableEq α] {f: α → BBResult l s} {S: Finset α}:
  (Finset.fold BBResult.join B f S).undec = B.undec + ∑ a ∈ S, (f a).undec
    /- Finset.fold (hc:=Multiset.add.commutative) B.undec (λ a ↦ f a |>.undec) S -/
  :=
by induction S using Finset.induction with
| empty => simp
| @insert a S' hA IH =>
  simp only [Finset.fold_insert hA, join, Finset.sum_insert hA, IH]; exact add_left_comm _ _ _

@[simp]
theorem Multiset.mem_sum [DecidableEq α] [DecidableEq β] {f: α → Multiset β} {S: Finset α}:
  e ∈ ∑ a ∈ S, f a
  ↔ ∃ R ∈ S.image f, e ∈ R
  :=
by induction S using Finset.induction with
| empty => simp
| @insert a S' hA IH => simp

@[simp]
theorem Multiset.add_empty [DecidableEq α] {A B: Multiset α}: A + B = 0 ↔ A = 0 ∧ B = 0 :=
by rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero, ← Multiset.card_eq_zero,
       Multiset.card_add, Nat.add_eq_zero_iff]

@[simp]
theorem Multiset.sum_empty_iff_all_empty [DecidableEq α] [DecidableEq β] {f: α → Multiset β} {S: Finset α}:
  ∑ a ∈ S, f a = 0 ↔ ∀ a ∈ S, f a = 0 :=
by induction S using Finset.induction with
| empty => simp
| @insert A S hA IH => simp [Finset.sum_insert hA, IH]

def BBResult.from_haltm {M: Machine l s} (h: HaltM M α): BBResult l s := match h with
| .unknown _ => { val := 0, undec := {M}}
| .halts_prf n _ _ => { val := n, undec := {}}
| .loops_prf _ => {val := 0, undec := {}}

def used_states (M: Machine l s): (Finset (Label l)) :=
  Finset.univ (α:=Label l) |>.filter (λ l ↦ (∃sym, M.get l sym ≠ .halt) ∨ (∃ lab sym sym' dir, M.get lab sym = .next sym' dir l))

lemma used_states.mono (h: A.state ∈ used_states M) (hAB: A -[M]{n}-> B): B.state ∈ used_states M := by
  induction hAB with
  | refl => exact h
  | succ hAB _ IH =>
    obtain ⟨sym, dir, hMA, _⟩ := Machine.step.some_rev hAB
    exact IH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨_, _, sym, dir, hMA⟩⟩)

lemma used_states.mono_default (h: default ∈ used_states M) (hAB: default -[M]{n}-> B):
    B.state ∈ used_states M :=
  used_states.mono h hAB

def used_symbols (M: Machine l s): Finset (Symbol s) :=
  Finset.univ (α:=Symbol s) |>.filter (λ s ↦ (∃lab, M.get lab s ≠ .halt) ∨ (∃lab sym dir lab', M.get lab sym = .next s dir lab'))

lemma used_symbols.mono (hA: ∀ i, A.tape.nth i ∈ used_symbols M) (hAB: A -[M]{n}-> B): ∀ j, B.tape.nth j ∈ used_symbols M := by
  induction hAB with
  | refl => exact hA
  | succ hAB _ IH =>
    obtain ⟨sym, dir, hMA, hBt⟩ := Machine.step.some_rev hAB
    refine IH fun i => ?_
    rw [hBt]
    cases dir <;> simp only [Turing.Tape.move_left_nth, Turing.Tape.move_right_nth, Turing.Tape.write_nth] <;>
      split_ifs
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨_, _, .left, _, hMA⟩⟩
    · exact hA (i - 1)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨_, _, .right, _, hMA⟩⟩
    · exact hA (i + 1)

lemma used_symbols.mono_default (h: default ∈ used_symbols M) (hB: default -[M]{n}-> B):
    B.tape.head ∈ used_symbols M :=
  used_symbols.mono (fun j => by rw [show (default : Config l s).tape.nth j = default by exact Turing.Tape.default_nth]; exact h) hB 0

def usable_states (M: Machine l s): Finset (Label l) :=
  used_states M ∪ if hM: (Finset.univ \ used_states M).Nonempty then {(Finset.univ \ (used_states M)).min' hM} else ∅

def usable_symbols (M: Machine l s): Finset (Symbol s) :=
  used_symbols M ∪ if hM: (Finset.univ \ used_symbols M).Nonempty then {(Finset.univ \ (used_symbols M)).min' hM} else ∅

def possible_statements (M: Machine l s): Finset (Stmt l s) :=
  usable_symbols M ×ˢ Finset.univ (α:=Turing.Dir) ×ˢ usable_states M |>.image
    λ ⟨sym, dir, lab⟩ ↦ .next sym dir lab

lemma possible_statements.all_next {M: Machine l s}:
    ∀ S ∈ possible_statements M, ∃ sym dir lab, S = .next sym dir lab := by
  intro S hS
  simp only [possible_statements, Finset.mem_image, Prod.exists] at hS
  obtain ⟨sym, dir, lab, _, rfl⟩ := hS
  exact ⟨sym, dir, lab, rfl⟩

lemma update_with.le_halt_trans {M: Machine l s} {lab: Label l} {sym: Symbol s} (h: M.get lab sym = .halt):
    (M.update_with lab sym (.next sym' dir lab')).n_halting_trans = M.n_halting_trans - 1 := by
  simp only [Machine.n_halting_trans]
  rw [← Finset.card_erase_of_mem (s := M.halting_trans) (a := (lab, sym))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
  refine congrArg Finset.card (Finset.ext fun ⟨L, S⟩ => ?_)
  simp only [Machine.halting_trans, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, ne_eq, Prod.mk.injEq, Machine.update_with.get]
  split_ifs with heq
  · simp [heq]
  · exact ⟨fun hg => ⟨fun ⟨hL, hS⟩ => heq ⟨hL.symm, hS.symm⟩, hg⟩, And.right⟩

lemma update_with.le_halt_trans' {M: Machine l s} {lab: Label l} {sym: Symbol s} (h: M.get lab sym = .halt) (hS: S = .next sym' dir lab'):
    (update_with M lab sym S).n_halting_trans = M.n_halting_trans - 1 :=
  hS ▸ update_with.le_halt_trans h

def next_machines (M: Machine l s) (lab: Label l) (sym: Symbol s): Finset (Machine l s) :=
  usable_symbols M ×ˢ Finset.univ (α:=Turing.Dir) ×ˢ usable_states M |>.image
    λ ⟨S, D, L⟩ ↦ update_with M lab sym (.next S D L)

@[simp]
lemma next_machines.halttrans_le {M: Machine l s} {lab: Label l} {sym: Symbol s} (h: M.get lab sym = .halt):
    ∀ M' ∈ next_machines M lab sym, M'.n_halting_trans = M.n_halting_trans - 1 := by
  intro M' hM'
  simp only [next_machines, Finset.mem_image, Prod.exists] at hM'
  obtain ⟨S, D, L, _, rfl⟩ := hM'
  exact update_with.le_halt_trans h

set_option linter.unusedVariables false in
/--
TNF enumeration function.

This enumerates TMs in TNF form starting from M and tries to decide
them using the decider. It blocks the unwrapping at undecided TMs.
-/
def BBCompute (decider: (M': Machine l s) → HaltM M' Unit) (M: Machine l s): BBResult l s :=
match decider M with
| .loops_prf _ => { val := 0, undec := {} } -- If this one loops, then the descendents also loop
| .halts_prf n C hC =>
  if hMn: M.n_halting_trans > 1 then
    Finset.fold BBResult.join { val := n, undec := {} } (λ M' ↦ BBCompute decider M'.val) $
    (next_machines M C.state C.tape.head).attach
  else
    { val := n, undec := {}}
| .unknown _ => { val := 0, undec := {M} } -- This machine is undecided, no need to go further
termination_by M.n_halting_trans
decreasing_by
  have hCl : M.get C.state C.tape.head = .halt := by simpa [Machine.LastState] using hC.1
  rw [next_machines.halttrans_le hCl M'.1 M'.2]
  exact Nat.sub_one_lt_of_lt hMn

namespace BBCompute

lemma is_child.used_states_mono (h: M ≤c M'): used_states M ⊆ used_states M' := by
  intro lab hlab
  simp only [used_states, Finset.mem_filter, Finset.mem_univ, true_and] at hlab ⊢
  rcases hlab with ⟨sym, hM⟩ | ⟨lab', sym, sym', dir, hM⟩
  · exact .inl ⟨sym, ((h lab sym).resolve_left hM) ▸ hM⟩
  · exact .inr ⟨lab', sym, sym', dir, ((h lab' sym).resolve_left (by simp [hM])).symm.trans hM⟩

lemma is_child.used_symbols_mono (h: M ≤c M'): used_symbols M ⊆ used_symbols M' := by
  intro sym hsym
  simp only [used_symbols, Finset.mem_filter, Finset.mem_univ, true_and] at hsym ⊢
  rcases hsym with ⟨lab, hM⟩ | ⟨lab, sym', dir, lab', hM⟩
  · exact .inl ⟨lab, ((h lab sym).resolve_left hM) ▸ hM⟩
  · exact .inr ⟨lab, sym', dir, lab', ((h lab sym').resolve_left (by simp [hM])).symm.trans hM⟩

lemma update_with.is_child (hUpd: M.get sym lab = .halt): M ≤c (update_with M sym lab (.next sym' dir lab')) :=
  fun nlab nsym => by
    simp only [Machine.update_with.get]
    split_ifs with heq
    · exact .inl (heq.1 ▸ heq.2 ▸ hUpd)
    · exact .inr rfl

lemma next_machines.is_child (hM: M.get sym lab = .halt) (hMn: Mn ∈ next_machines M sym lab): M ≤c Mn := by
  simp only [next_machines, Finset.mem_image, Prod.exists] at hMn
  obtain ⟨_, _, _, _, rfl⟩ := hMn
  exact update_with.is_child hM

lemma undec_is_child (hM: M' ∈ (BBCompute decider M).undec): M ≤c M' := by
  induction M using BBCompute.induct decider with
  | case1 M _ Mdec => unfold BBCompute at hM; simp [Mdec] at hM
  | case4 M _ Mdec =>
    unfold BBCompute at hM
    simp only [Mdec, Multiset.mem_singleton] at hM
    exact hM ▸ is_child.refl
  | case3 M _ _ _ Mdec h => unfold BBCompute at hM; simp [Mdec, h] at hM
  | case2 M _ C Clast Mdec Mntrans IH =>
    unfold BBCompute at hM
    simp only [Mdec, Mntrans, ↓reduceDIte, BBResult.join.fold_join,
      Multiset.empty_eq_zero, zero_add, Multiset.mem_sum, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists] at hM
    obtain ⟨_, ⟨Mc, hMc, rfl⟩, hMc'⟩ := hM
    have hCl : M.get C.state C.tape.head = .halt := by simpa [Machine.LastState] using Clast.1
    exact is_child.isTrans.trans _ _ _ (IH ⟨Mc, hMc⟩ hMc') (next_machines.is_child hCl hMc)

lemma is_child.perm_unused_states {M M': Machine l s} (h: M ≤c M')
    (hq: q ∉ TM.Busybeaver.used_states M) (hq': q' ∉ TM.Busybeaver.used_states M): M ≤c M'.perm q q' := by
  intro lab sym
  simp only [used_states, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
    not_not] at hq hq'
  by_cases hlq : lab = q
  · exact .inl (hlq ▸ hq.1 sym)
  by_cases hlq' : lab = q'
  · exact .inl (hlq' ▸ hq'.1 sym)
  rcases h lab sym with h' | h'
  · exact .inl h'
  right
  simp only [Machine.perm, Machine.map'_get, Machine.swap.ne hlq hlq', ← h']
  cases hget : M.get lab sym with
  | halt => rfl
  | next sym' dir nlab =>
    have h1 : nlab ≠ q := fun hn => hq.2 lab sym sym' dir (hn ▸ hget)
    have h2 : nlab ≠ q' := fun hn => hq'.2 lab sym sym' dir (hn ▸ hget)
    simp only [Machine.swap.ne h1 h2]

lemma is_child.translate_unused_symbols {M M': Machine l s} (h: M ≤c M')
    (hs: S ∉ TM.Busybeaver.used_symbols M) (hs': S' ∉ TM.Busybeaver.used_symbols M): M ≤c M'.translated S S' := by
  intro lab sym
  simp only [used_symbols, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
    not_not] at hs hs'
  by_cases hsS : sym = S
  · exact .inl (hsS ▸ hs.1 lab)
  by_cases hsS' : sym = S'
  · exact .inl (hsS' ▸ hs'.1 lab)
  rcases h lab sym with h' | h'
  · exact .inl h'
  right
  simp only [Machine.translated, Machine.map'_get, Machine.swap.ne hsS hsS', ← h']
  cases hget : M.get lab sym with
  | halt => rfl
  | next sym' dir nlab =>
    have h1 : sym' ≠ S := fun hn => hs.2 lab sym dir nlab (hn ▸ hget)
    have h2 : sym' ≠ S' := fun hn => hs'.2 lab sym dir nlab (hn ▸ hget)
    simp only [Machine.swap.ne h1 h2]

lemma next_machines.terminates_children (hM': M ≤c M')
    (hlabz: default ∈ used_states M) (hsymz: default ∈ used_symbols M)
    (hlabC: C.state ∈ used_states M) (hheadC: C.tape.head ∈ used_symbols M):
    (M'.LastState C) ∨ (∃Mc ∈ next_machines M C.state C.tape.head, ∃Mh, (Mh ~m M') ∧ Mc ≤c Mh) := by
  match hM'C : M'.get C.state C.tape.head with
  | .halt => exact .inl (by simp [Machine.LastState, hM'C])
  | .next sym dir lab =>
    right
    wlog hsym : sym ∈ usable_symbols M generalizing M' sym
    · have hsymUnused : sym ∉ used_symbols M := fun hs => hsym (Finset.mem_union_left _ hs)
      have unused_symbols : (Finset.univ \ used_symbols M).Nonempty :=
        ⟨sym, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsymUnused⟩⟩
      let newsym := (Finset.univ \ used_symbols M).min' unused_symbols
      have hnsym : newsym ∉ used_symbols M :=
        (Finset.mem_sdiff.mp (Finset.min'_mem _ unused_symbols)).2
      obtain ⟨Mc, hMc, Mh, hMhl, hMhr⟩ := @this (M'.translated sym newsym)
        (is_child.translate_unused_symbols hM' hsymUnused hnsym) newsym
        (by
          have h1 : C.tape.head ≠ sym := fun he => hsymUnused (he ▸ hheadC)
          have h2 : C.tape.head ≠ newsym := fun he => hnsym (he ▸ hheadC)
          simp [Machine.translated, Machine.swap.ne h1 h2, hM'C])
        (by simp [usable_symbols, unused_symbols, newsym])
      have hsym0 : sym ≠ default := fun he => hsymUnused (he ▸ hsymz)
      have hnsym0 : newsym ≠ default := fun he => hnsym (he ▸ hsymz)
      exact ⟨Mc, hMc, Mh, hMhl.trans _ _ _ (Isomorph.symbols sym newsym M' hsym0 hnsym0).symm, hMhr⟩
    wlog hlab : lab ∈ usable_states M generalizing M' lab
    · have hlabUnused : lab ∉ used_states M := fun hl => hlab (Finset.mem_union_left _ hl)
      have unused_states : (Finset.univ \ used_states M).Nonempty :=
        ⟨lab, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlabUnused⟩⟩
      let newlab := (Finset.univ \ used_states M).min' unused_states
      have hnlab : newlab ∉ used_states M :=
        (Finset.mem_sdiff.mp (Finset.min'_mem _ unused_states)).2
      obtain ⟨Mc, hMc, Mh, hMhl, hMhr⟩ := @this newlab (M'.perm lab newlab)
        (is_child.perm_unused_states hM' hlabUnused hnlab)
        (by
          have h1 : C.state ≠ lab := fun he => hlabUnused (he ▸ hlabC)
          have h2 : C.state ≠ newlab := fun he => hnlab (he ▸ hlabC)
          simp [Machine.perm, Machine.swap.ne h1 h2, hM'C])
        (by simp [usable_states, unused_states, newlab])
      have hlab0 : lab ≠ default := fun he => hlabUnused (he ▸ hlabz)
      have hnlab0 : newlab ≠ default := fun he => hnlab (he ▸ hlabz)
      exact ⟨Mc, hMc, Mh, hMhl.trans _ _ _ (Isomorph.states lab newlab M' hlab0 hnlab0).symm, hMhr⟩
    refine ⟨update_with M C.state C.tape.head (.next sym dir lab),
      Finset.mem_image.mpr ⟨(sym, dir, lab), Finset.mem_product.mpr ⟨hsym, Finset.mem_product.mpr ⟨Finset.mem_univ _, hlab⟩⟩, rfl⟩,
      M', Isomorph.refl _, fun lab' sym' => ?_⟩
    simp only [Machine.update_with.get]
    split_ifs with heq
    · exact .inr (heq.1 ▸ heq.2 ▸ hM'C.symm)
    · exact hM' lab' sym'

lemma Finset.fold_attach {S: Finset α} [DecidableEq α] [Std.Commutative op] [Std.Associative op]:
    Finset.fold op B (f ∘ Subtype.val) S.attach = Finset.fold op B f S := by
  rw [← Finset.fold_image Subtype.coe_injective.injOn, Finset.attach_image_val]

private lemma fold_max_eq_max_fold_zero {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ) (n : ℕ) :
    Finset.fold Max.max n f S = Max.max n (Finset.fold Max.max 0 f S) := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.fold_insert ha, ih, Nat.max_left_comm]

/--
The BBCompute function is correct when called on a machine that uses the default symbol and state.

Some explanations about the hypotheses:
- h: there are no undecided machines
- hsym/hlab: the initial machine uses the default symbol/state (it defines a transition for the empty tape
-/
theorem correct
    (h: (BBCompute decider M).undec = ∅)
    (hsym: default ∈ used_symbols M)
    (hlab: default ∈ used_states M):
    (BBCompute decider M).val = Busybeaver' l s (terminating_children M) := by
  induction M using BBCompute.induct decider with
  | case1 M' nonhalt h' =>
    unfold BBCompute; simp only [h']
    have hempty : terminating_children M' = ∅ :=
      Finset.eq_empty_of_forall_notMem fun T hT => by
        simp only [terminating_children, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact hT.halt_of_halt_parent nonhalt ⟨T.n, T.terminates⟩
    simp [hempty]
  | case4 M _ dec => unfold BBCompute at h; simp [dec] at h
  | case3 M nh C Clast h' hntrans =>
    unfold BBCompute; simp only [h', hntrans, ↓reduceDIte]
    have hMn : M.n_halting_trans = 1 := by
      have hne0 : M.n_halting_trans ≠ 0 := fun hz =>
        Machine.halting_trans.eq_zero_nonhalts hz ⟨nh, C, Clast⟩
      omega
    simp [terminating_children.one_transition ⟨C, Clast⟩ hMn]
  | case2 M nh C Clast h' hntrans IH =>
    unfold BBCompute at h ⊢
    simp only [h', hntrans, ↓reduceDIte, BBResult.join.fold_join,
      Multiset.empty_eq_zero, zero_add, Multiset.sum_empty_iff_all_empty,
      Finset.mem_attach, forall_true_left, Subtype.forall] at h
    simp only [h', hntrans, ↓reduceDIte, BBResult.join.fold_max]
    have hCl : M.get C.state C.tape.head = .halt := by simpa [Machine.LastState] using Clast.1
    have hMn : ∀ Mn ∈ next_machines M C.state C.tape.head,
        (BBCompute decider Mn).val = Busybeaver' l s (terminating_children Mn) := fun Mn Hmn =>
      have hMchild := next_machines.is_child hCl Hmn
      IH ⟨Mn, Hmn⟩ (h Mn Hmn) (is_child.used_symbols_mono hMchild hsym)
        (is_child.used_states_mono hMchild hlab)
    have hTerm : terminating_children M =
        (terminating_children M).filter (·.M.get C.state C.tape.head = .halt) ∪
        (terminating_children M).filter (·.M.get C.state C.tape.head ≠ .halt) := by
      ext T
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => (em _).imp (And.intro h) (And.intro h), fun h => h.elim And.left And.left⟩
    rw [hTerm, Busybeaver'.union_max]
    have hSameM : Busybeaver' l s ((terminating_children M).filter (·.M.get C.state C.tape.head = .halt)) = nh := by
      refine Busybeaver'.eq_of_all_eq
        ⟨⟨M, nh, C, Clast⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, is_child.refl⟩, hCl⟩⟩ ?_
      intro ⟨M', n', M'term⟩ hM'
      simp only [Finset.mem_filter, terminating_children, Finset.mem_univ, true_and] at hM'
      exact M'term.deterministic ⟨C, by simpa [Machine.LastState] using hM'.2, hM'.1.multistep Clast.2⟩
    rw [hSameM]
    have hfold :
        Finset.fold Max.max nh (fun M' : { x // x ∈ next_machines M C.state C.tape.head } => (BBCompute decider M'.val).val)
          (next_machines M C.state C.tape.head).attach =
        Max.max nh (Finset.fold Max.max 0 (Busybeaver' l s)
          ((next_machines M C.state C.tape.head).image terminating_children)) := by
      change Finset.fold Max.max nh ((fun M' => (BBCompute decider M').val) ∘ Subtype.val) _ = _
      rw [Finset.fold_attach,
        Finset.fold_congr (g := Busybeaver' l s ∘ terminating_children) hMn,
        ← Finset.fold_image_idem, fold_max_eq_max_fold_zero]
    rw [hfold, Busybeaver'.fold_max_eq_fold_union]
    refine congrArg (Max.max nh) (Busybeaver'.biject_fold ?_ ?_)
    · intro M' hM'
      simp only [Finset.mem_fold_union, Finset.mem_image, id_eq] at hM'
      obtain ⟨_, ⟨child, hchild, rfl⟩, hM'child⟩ := hM'
      simp only [terminating_children, Finset.mem_filter, Finset.mem_univ, true_and] at hM'child
      refine ⟨M', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        is_child.isTrans.trans _ _ _ hM'child (next_machines.is_child hCl hchild)⟩, ?_⟩, rfl⟩
      simp only [next_machines, Finset.mem_image, Prod.exists] at hchild
      obtain ⟨S, D, L, _, rfl⟩ := hchild
      have hget := hM'child C.state C.tape.head
      simp only [Machine.update_with.get, and_self, ↓reduceIte, reduceCtorEq, false_or] at hget
      rw [← hget]; exact fun h => by cases h
    · intro M' hM'
      simp only [Finset.mem_filter, terminating_children, Finset.mem_univ, true_and] at hM'
      have hCs := used_states.mono_default hlab Clast.2
      have hCt := used_symbols.mono_default hsym Clast.2
      rcases next_machines.terminates_children hM'.1 hlab hsym hCs hCt with hLast | ⟨Mc, hMc, Mh, hMhh, hMhc⟩
      · exact absurd (by simpa [Machine.LastState] using hLast) hM'.2
      exact ⟨⟨Mh, M'.n, hMhh.symm.same_halt_time M'.terminates⟩,
        Finset.mem_fold_union.mpr ⟨terminating_children Mc,
          Finset.mem_image.mpr ⟨Mc, hMc, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMhc⟩⟩, rfl⟩

def m1RB (l s): Machine l s := (default: Machine l s).update_with 0 0 (.next 1 .right 1)

lemma correct_1RB (h: (BBCompute decider (m1RB l s)).undec = ∅):
    (BBCompute decider (m1RB l s)).val = Busybeaver' l s (terminating_children (m1RB l s)) :=
  correct h
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨0, by simp [m1RB]⟩⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨0, by simp [m1RB]⟩⟩)

def m0RB (l s): Machine l s := (default: Machine l s).update_with 0 0 (.next 0 .right 1)

lemma correct_0RB (h: (BBCompute decider (m0RB l s)).undec = ∅):
    (BBCompute decider (m0RB l s)).val = Busybeaver' l s (terminating_children (m0RB l s)) :=
  correct h
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨0, by simp [m0RB]⟩⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl ⟨0, by simp [m0RB]⟩⟩)

private lemma is_child_update_default {M : Machine l s} {st : Stmt l s}
    (h : M.get 0 0 = st) : (default : Machine l s).update_with 0 0 st ≤c M :=
  fun lab sym => by
    simp only [Machine.update_with.get]
    split_ifs with heq
    · exact .inr (heq.1 ▸ heq.2 ▸ h.symm)
    · exact .inl (by simp [default, Machine.get])

lemma only_0RB_1RB (hl: l ≠ 0): Busybeaver l s = Busybeaver' l s (terminating_children (m0RB l s) ∪ terminating_children (m1RB l s)) := by
  rw [symm.only_right]
  refine Busybeaver'.biject_fold ?_ ?_
  · intro M' hM'
    simp only [symm.GoingTo, Finset.mem_filter, Finset.mem_univ, true_and] at hM'
    obtain ⟨sym, lab, hsl⟩ := hM'
    change M'.M.get 0 0 = .next sym .right lab at hsl
    by_cases labz : lab = 0
    · exact absurd ⟨M'.n, M'.terminates⟩ (nonHalting_of_right_self (labz ▸ hsl))
    have h01 : (0 : Label l) ≠ 1 := fun h => hl (Nat.succ.inj (Fin.one_eq_zero_iff.mp h.symm))
    wlog hlab : lab = 1 generalizing M' lab
    · let Mpermed := Transformation.lift_terminating (perm.isTransformation (q := lab) (q' := 1))
        (congrArg (Config.mk · default) (Machine.swap.ne (Ne.symm labz) h01)) M'
      exact this Mpermed 1 (by
        simp [Mpermed, Transformation.lift_terminating, Machine.perm,
          Machine.swap.ne (Ne.symm labz) h01, hsl]) (Ne.symm h01) rfl
    subst hlab
    cases s with
    | zero =>
      rw [Fin.fin_one_eq_zero sym] at hsl
      exact ⟨M', Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, is_child_update_default hsl⟩), rfl⟩
    | succ s =>
      by_cases hsym : sym = 0
      · exact ⟨M', Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, is_child_update_default (hsym ▸ hsl)⟩), rfl⟩
      have h01s : (0 : Symbol (s + 1)) ≠ 1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
      wlog hsym' : sym = 1 generalizing M' sym
      · let Mpermed := Transformation.lift_terminating
          (translated.transformation (S := sym) (S' := 1) (Ne.symm hsym) h01s)
          (congrArg (Config.mk default) (by rw [show (default : Config l (s + 1)).tape = default from rfl, Turing.Tape.translate, Turing.Tape.map_default])) M'
        exact this 1 Mpermed (by
          simp [Mpermed, Transformation.lift_terminating, Machine.translated,
            Machine.swap.ne (Ne.symm hsym) h01s, hsl]) (Ne.symm h01s) rfl
      subst hsym'
      exact ⟨M', Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, is_child_update_default hsl⟩), rfl⟩
  · intro M' hM'
    simp only [Finset.mem_union, terminating_children, Finset.mem_filter, Finset.mem_univ, true_and] at hM'
    refine ⟨M', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rcases hM' with hM' | hM'
    · have h0 := hM' 0 0
      simp only [m0RB, Machine.update_with.get, and_self, ↓reduceIte, reduceCtorEq, false_or] at h0
      exact ⟨0, 1, h0.symm⟩
    · have h0 := hM' 0 0
      simp only [m1RB, Machine.update_with.get, and_self, ↓reduceIte, reduceCtorEq, false_or] at h0
      exact ⟨1, 1, h0.symm⟩

theorem correct_complete (hl: l ≠ 0) (h: (BBResult.join (BBCompute decider (m0RB l s)) (BBCompute decider (m1RB l s))).undec = ∅):
    Busybeaver l s = (BBResult.join (BBCompute decider (m0RB l s)) (BBCompute decider (m1RB l s))).val := by
  simp only [BBResult.join, Multiset.empty_eq_zero, Multiset.add_empty] at h
  rw [only_0RB_1RB hl, Busybeaver'.union_max]
  exact congrArg₂ Max.max (correct_0RB h.1).symm (correct_1RB h.2).symm

end BBCompute
