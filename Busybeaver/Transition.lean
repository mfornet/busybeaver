/-
This file defines _transitions_ and their properties.

A transition is a pair (label, symbol).
-/

-- TODO: Rewrite in terms of TM.Model rather than TM.Machine
import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability

namespace TM.Table

--- Computes the set of halting transitions of a given machine
---
--- This version is easy to reason about but fairly inneficient, see [Machine.halting_trans_impl]
--- for as better definition
def Machine.halting_trans (M: Machine l s) :=
  (Finset.univ (α:=Label l × Symbol s)).filter (λ pair ↦ M.get pair.1 pair.2 = .halt)

private def Machine.halting_trans_impl (M: Machine l s): Finset <| Label l × Symbol s :=
  List.toFinset <|
    List.finRange M.vals.size |>.filterMap λ idx ↦ match M.vals[idx] with
      | .halt => .some <| M.get_lab_sym idx
      | .next _ _ _ => .none

@[csimp]
lemma Machine.halting_trans.impl : @Machine.halting_trans = @Machine.halting_trans_impl := by
  funext l s M
  ext ⟨lab, sym⟩
  simp only [Machine.halting_trans, Machine.halting_trans_impl, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_toFinset, List.mem_filterMap, List.mem_finRange]
  constructor
  · intro heq
    refine ⟨M.get_index lab sym, ?_⟩
    simp only [Machine.get] at heq
    simp [heq]
  · rintro ⟨a, ha⟩
    cases hval : M.vals[a] with
    | halt =>
      simp only [hval, Option.some.injEq] at ha
      have hidx : M.get_index lab sym = a := by
        have := Machine.get_index_get_lab_sym (M := M) (idx := a)
        rwa [ha] at this
      simp only [Machine.get, hidx, hval]
    | next _ _ _ => simp [hval] at ha

@[simp]
lemma Machine.halting_trans.mem_iff {M: Machine l s}: (lab, sym) ∈ M.halting_trans ↔ M.get lab sym = .halt :=
  by simp [Machine.halting_trans]

def Machine.n_halting_trans (M: Machine l s) := M.halting_trans.card

def Machine.trans_reachable_from (M: Machine l s)
  (lab: Label l) (sym: Symbol s) (C: Config l s): Prop :=
  ∃B n, (C -[M]{n}-> B) ∧ B.state = lab ∧ B.tape.head = sym

def Machine.trans_unreachable_from (M: Machine l s)
  (lab: Label l) (sym: Symbol s) (C: Config l s) := ¬(M.trans_reachable_from lab sym C)

namespace Machine.halting_trans

theorem all_unreachable {M: Machine l s} (h: ∀T ∈ M.halting_trans, M.trans_unreachable_from T.1 T.2 default):
  ¬(M.halts default) :=
by
  rintro ⟨n, C, hC, hR⟩
  apply h (C.state, C.tape.head) (by simpa [Machine.LastState] using hC)
  exact ⟨C, n, hR, rfl, rfl⟩

lemma empty_loops {M: Machine l s} (h: M.halting_trans = ∅): ¬(M.halts default) :=
by
  apply all_unreachable
  simp [h]

lemma eq_zero_nonhalts {M: Machine l s} (hM: M.n_halting_trans = 0): ¬M.halts default := by
  apply empty_loops
  simpa [Machine.n_halting_trans] using hM

end Machine.halting_trans
