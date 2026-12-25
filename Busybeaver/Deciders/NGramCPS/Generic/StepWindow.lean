import Busybeaver.Deciders.NGramCPS.Generic.Windows

/-!
Generic port of `NGramCPS.StepWindowLemmas`: how tape windows transform under a single
`gstep`-style move, over an arbitrary alphabet `α`.
-/

open TM.Table

namespace NGramCPS.Generic

variable {l : ℕ} {α : Type _} [Inhabited α]

private lemma take_cons_toArray_eq_shiftInNear (n : ℕ) (a : α) (lb : Turing.ListBlank α) :
    ((lb.cons a).take (n + 1)).toArray = NGramCPS.shiftInNear a (lb.take (n + 1)).toArray := by
  apply Array.ext
  · simp [NGramCPS.shiftInNear, Turing.ListBlank.take.length]
  · intro i hi1 hi2
    cases i with
    | zero => simp [NGramCPS.shiftInNear]
    | succ j =>
        have hj : j < n := by simpa [Turing.ListBlank.take.length] using hi1
        have hpop : j < (lb.take (n + 1)).toArray.pop.size := by
          simpa [Turing.ListBlank.take.length] using hj
        rw [List.getElem_toArray, Turing.ListBlank.take_nth (Nat.succ_lt_succ hj),
            Turing.ListBlank.cons_nth_succ]
        have h1 : (lb.take (n + 1)).toArray.pop[j]'hpop = lb.nth j := by
          rw [Array.getElem_pop, List.getElem_toArray,
              Turing.ListBlank.take_nth (Nat.lt_succ_of_lt hj)]
        exact h1.symm.trans (Array.getElem_append_right' #[a] hpop)

lemma rightWindowAt_moveRight (n k : ℕ) (A : GConfig l α) (writeSym : α) (nextState : Label l) :
    rightWindowAt n k { state := nextState, tape := (A.tape.write writeSym).move .right } =
      rightWindowAt n (k + 1) A := rfl

lemma leftWindowAt_moveLeft (n k : ℕ) (A : GConfig l α) (writeSym : α) (nextState : Label l) :
    leftWindowAt n k { state := nextState, tape := (A.tape.write writeSym).move .left } =
      leftWindowAt n (k + 1) A := rfl

lemma leftWindowAt_moveRight_zero_succ (n : ℕ) (A : GConfig l α) (writeSym : α)
    (nextState : Label l) :
    leftWindowAt (n + 1) 0 { state := nextState, tape := (A.tape.write writeSym).move .right } =
      NGramCPS.shiftInNear writeSym (leftWindowAt (n + 1) 0 A) :=
  take_cons_toArray_eq_shiftInNear n writeSym A.tape.left

lemma rightWindowAt_moveLeft_zero_succ (n : ℕ) (A : GConfig l α) (writeSym : α)
    (nextState : Label l) :
    rightWindowAt (n + 1) 0 { state := nextState, tape := (A.tape.write writeSym).move .left } =
      NGramCPS.shiftInNear writeSym (rightWindowAt (n + 1) 0 A) :=
  take_cons_toArray_eq_shiftInNear n writeSym A.tape.right

lemma leftWindowAt_moveRight_succ (n k : ℕ) (A : GConfig l α) (writeSym : α)
    (nextState : Label l) :
    leftWindowAt n (k + 1) { state := nextState, tape := (A.tape.write writeSym).move .right } =
      leftWindowAt n k A :=
  congrArg (fun lb => ((lb.drop k).take n).toArray) (Turing.ListBlank.tail_cons writeSym A.tape.left)

lemma rightWindowAt_moveLeft_succ (n k : ℕ) (A : GConfig l α) (writeSym : α)
    (nextState : Label l) :
    rightWindowAt n (k + 1) { state := nextState, tape := (A.tape.write writeSym).move .left } =
      rightWindowAt n k A :=
  congrArg (fun lb => ((lb.drop k).take n).toArray) (Turing.ListBlank.tail_cons writeSym A.tape.right)

end NGramCPS.Generic
