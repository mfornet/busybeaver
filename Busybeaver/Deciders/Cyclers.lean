import Busybeaver.TM.Model.ClosedSet

/-
Loopers are machines going through the same configuration twice.

It is enough to find a looping state, and to show that the machine reaches this state to show that the
machine loops

Note that because of the HaltM monad, execution of the machine can stop early with a halting certificate.
-/

namespace Deciders.Cyclers

open TM.Model

variable {M : Type _} [TM.Model M]

private structure RunnerState (m : M) (k b : ℕ) where
  cfg : TM.Model.Config M
  multistep : default -[m]{k}->' cfg
  multistepBase : default -[m]{b}->>' cfg

private def advance (m : M) (σ : RunnerState m k b) :
    TM.Model.HaltM m (Σ b', RunnerState m (k + 1) b') :=
  match hstep : TM.Model.step m σ.cfg with
  | ⟨dn, .halted _⟩ =>
      .halts_prf b σ.cfg ⟨by simp [TM.Model.LastState, hstep], σ.multistepBase⟩
  | ⟨dn, .continue nxt⟩ =>
      .unknown ⟨b + dn, {
        cfg := nxt
        multistep := TM.Model.Multistep.trans σ.multistep
          (TM.Model.Multistep.single (by simp [TM.Model.Step, hstep]))
        multistepBase := TM.Model.MultistepBase.trans σ.multistepBase
          (TM.Model.MultistepBase.single (by simp [TM.Model.StepBase, hstep]))
      }⟩

@[specialize bound]
def looperDecider (bound : ℕ) (m : M) : TM.Model.HaltM m Unit := Id.run do
  let rec looperDecInner (bound : ℕ)
      {ktort btort} (tort : RunnerState m ktort btort)
      {kheir bheir} (heir : RunnerState m kheir bheir)
      (hht : tort.cfg -[m]->*' heir.cfg) : TM.Model.HaltM m Unit := match bound with
    | 0 => .unknown ()
    | n + 1 => do
        let ⟨_, heir1⟩ ← advance m heir
        let ⟨_, nheir⟩ ← advance m heir1
        let ⟨_, ntort⟩ ← advance m tort
        have hAdv : ∃ nth, ntort.cfg -[m]{nth + 1}->' nheir.cfg := by
          obtain ⟨nth, hnth⟩ := TM.Model.Machine.EvStep.to_multistep hht
          have h1 : tort.cfg -[m]{1}->' ntort.cfg :=
            TM.Model.Multistep.split_add tort.multistep ntort.multistep
          have h2 : heir.cfg -[m]{2}->' nheir.cfg :=
            TM.Model.Multistep.split_add heir.multistep nheir.multistep
          have htot : tort.cfg -[m]{1 + (nth + 1)}->' nheir.cfg := by
            rw [show 1 + (nth + 1) = nth + 2 by omega]
            exact TM.Model.Multistep.trans hnth h2
          exact ⟨nth, TM.Model.Multistep.split_add h1 htot⟩
        if heq : nheir.cfg = ntort.cfg then
          .loops_prf <| TM.Model.ClosedSet.nonHalting (p := (· = ntort.cfg))
            ⟨fun ⟨_, hA⟩ => by
              obtain ⟨nth, hcyc⟩ := hAdv
              subst hA; rw [heq] at hcyc
              exact ⟨⟨ntort.cfg, rfl⟩, TM.Model.Progress.from_multistep hcyc⟩,
             ⟨⟨ntort.cfg, rfl⟩, TM.Model.Multistep.to_evstep ntort.multistep⟩⟩
        else
          looperDecInner n ntort nheir (let ⟨_, h⟩ := hAdv; TM.Model.Multistep.to_evstep h)
  looperDecInner bound
    { cfg := default, multistep := .refl, multistepBase := .refl }
    { cfg := default, multistep := .refl, multistepBase := .refl }
    .refl

end Deciders.Cyclers
