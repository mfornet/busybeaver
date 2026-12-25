-- Rewrite in terms of TM.Model rather than TM.Machine
import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability
import Busybeaver.TM.Model.Reachability

namespace TM.Table

/--
A decider that explores a bounded number of steps of the machine and produces a
certificate that the machine halts if it finds the end.

This is more a proof of concept that simple verifiers are possible rather that an
actual verifier.
-/
-- def boundedExplore [Inhabited $ Label l] [Inhabited $ Symbol s] (bound: ℕ): HaltM M Unit := do
--   let cur: { s // M.Reaches init s } := ⟨init, Machine.Reaches.refl⟩
--   .unknown ()
def boundedExplore (bound: ℕ) (M: Machine l s): HaltM M { s // default -[M]{bound}-> s } :=
  let rec boundedExploreCore (left: ℕ) {k} (hk: left + k = bound) (σ: { s // init -[M]{k}-> s }):
    HaltM M { s // default -[M]{bound}-> s } := match left with
  | 0 => .unknown ⟨σ.val, by rw [Nat.zero_add] at hk; subst hk; exact σ.prop⟩
  | n + 1 => M.stepH σ >>= boundedExploreCore n (by rw [← hk, Nat.add_right_comm]; rfl)
  boundedExploreCore bound (Nat.add_zero bound) ⟨init, Machine.Multistep.refl⟩

end TM.Table

namespace Deciders.BoundExplore

open TM.Model

variable {M : Type _} [TM.Model M]

private structure ExploreState (m : M) (k b : ℕ) where
  cfg : Config M
  multistep : default -[m]{k}->' cfg
  multistepBase : default -[m]{b}->>' cfg

def boundedExplore (bound : ℕ) (m : M) : HaltM m { s // default -[m]{bound}->' s } :=
    let rec boundedExploreCore (left : ℕ) {k b}
        (hk : left + k = bound) (σ : ExploreState m k b) :
        HaltM m { s // default -[m]{bound}->' s } := match left with
    | 0 => .unknown ⟨σ.cfg, by rw [Nat.zero_add] at hk; subst hk; exact σ.multistep⟩
    | n + 1 =>
        match hstep : TM.Model.step m σ.cfg with
        | ⟨dn, .halted _⟩ =>
            .halts_prf b σ.cfg ⟨by simp [TM.Model.LastState, hstep], σ.multistepBase⟩
        | ⟨dn, .continue nxt⟩ =>
            boundedExploreCore n (by rw [← hk, Nat.add_right_comm]; rfl) {
              cfg := nxt
              multistep := Multistep.trans σ.multistep
                (Multistep.single (by simp [Step, hstep]))
              multistepBase := MultistepBase.trans σ.multistepBase
                (MultistepBase.single (n := dn) (by simp [StepBase, hstep]))
            }
    boundedExploreCore bound (Nat.add_zero bound) {
      cfg := default
      multistep := Multistep.refl
      multistepBase := MultistepBase.refl
    }

end Deciders.BoundExplore
