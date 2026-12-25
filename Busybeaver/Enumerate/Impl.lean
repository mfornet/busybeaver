/-
Implementation of the enumeration algorithm.

This hides the implementation details of the algorithm behind a `csimp`.
-/
import Busybeaver.Enumerate.Alg
import Batteries.Lean.System.IO

open TM.Table
namespace TM.Busybeaver

instance: Monad Task where
  pure := Task.pure
  bind := Task.bind

def PARA_DEPTH: ℕ := 3

lemma BBResult.join.rightcomm: RightCommutative (BBResult.join (l:=l) (s:=s)) where
  right_comm A B C := by
    simp only [BBResult.join, BBResult.mk.injEq]
    exact ⟨Nat.max_right_comm _ _ _, add_right_comm _ _ _⟩

def waitMultiset (S: Multiset (Task α)): Task (Multiset α) :=
  Quotient.liftOn S (λ L ↦ List.waitAll L |>.map Quotient.mk'') fun A B hAB => by
    simp only [Task.map]
    induction hAB with
    | nil => rfl
    | cons x _ ih =>
      exact congrArg Task.pure (congrArg (Multiset.cons x.get) (congrArg Task.get ih))
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | swap a b l =>
      exact congrArg Task.pure (Quot.sound (List.Perm.swap a.get b.get l.waitAll.get))

@[simp]
lemma waitMultiset.empty: (waitMultiset (∅: Multiset <| Task α)).get = 0 := rfl

@[simp]
lemma waitMultiset.get (f: α → Task β) (S: Multiset α): (waitMultiset <| S.map f).get = S.map (λ a ↦ f a |>.get) :=
  Quotient.inductionOn S fun L => by
    simp only [waitMultiset, Task.map]
    induction L with
    | nil => rfl
    | cons head tail IH =>
      simpa [List.waitAll, Task.bind, Task.map] using congrArg (Multiset.cons (f head).get) IH

set_option linter.unusedVariables false in
def BBComputeP (decider: (M': Machine l s) → HaltM M' Unit) (M: Machine l s): BBResult l s :=
  let rec loop (M: Machine l s): Task (BBResult l s) :=
    match decider M with
    | .loops_prf _ => .pure { val := 0, undec := {} } -- If this one loops, then the descendents also loop
    | .halts_prf n C hC =>
      if hMn: M.n_halting_trans <= 1 then
        .pure { val := n, undec := {}}
      else
      let next := (next_machines M C.state C.tape.head).val.attach
      if hMn': M.n_halting_trans > PARA_DEPTH then do
        let unquoted ← waitMultiset <| next.map (λ M' ↦ loop M'.val)
        return unquoted.foldl BBResult.join { val := n, undec := {} }
      else
        Task.spawn <| λ _ ↦
          next.map (λ M' ↦ BBCompute decider M'.val) |>.foldl BBResult.join { val := n, undec := {} }
    | .unknown _ => .pure { val := 0, undec := {M} } -- This machine is undecided, no need to go further
  termination_by M.n_halting_trans
  decreasing_by {
    obtain ⟨M', hM'⟩ := M'
    obtain ⟨hCl, _⟩ := hC
    simp [Machine.LastState] at hCl
    have hMM' := next_machines.halttrans_le hCl M' hM'
    simp_wf
    rw [hMM']
    simp at hMn
    exact Nat.sub_one_lt_of_lt hMn
  }
  loop M |>.get

private lemma fold_eq_foldl {l s} (b : BBResult l s) (S : Multiset (BBResult l s)) :
    Multiset.fold BBResult.join b S = S.foldl BBResult.join b := by
  induction S using Multiset.induction_on generalizing b with
  | empty => rfl
  | cons a t ih =>
    rw [Multiset.fold_cons_left, Multiset.foldl_cons, ih]; clear ih
    induction t using Multiset.induction_on generalizing b with
    | empty => exact BBResult.join.commutative.comm a b
    | cons x u ih2 =>
      rw [Multiset.foldl_cons, Multiset.foldl_cons, ih2, BBResult.join.rightcomm.right_comm]

@[csimp]
lemma BBCompute.impl: @BBCompute = @BBComputeP := by
  funext l s decider M
  induction M using BBCompute.induct decider with
  | case1 M' hM' h | case4 M' hM' h =>
    rw [BBCompute, BBComputeP, BBComputeP.loop]; simp only [h]
  | case3 M' n C hC h hntrans =>
    rw [BBCompute, BBComputeP, BBComputeP.loop]
    simp only [h, hntrans, ↓reduceDIte, Nat.not_lt.mp hntrans]
  | case2 M' n C hC h hntrans IH =>
    rw [BBCompute, BBComputeP, BBComputeP.loop]
    simp only [h, hntrans, ↓reduceDIte, Nat.not_le.mpr hntrans, Finset.fold, fold_eq_foldl,
      Finset.attach_val]
    split
    · simp only [Bind.bind, Pure.pure, Task.bind, waitMultiset.get]
      exact congrArg (Multiset.foldl BBResult.join _)
        (Multiset.map_congr rfl fun x _ => IH x)
    · simp only [Task.spawn]; rfl
