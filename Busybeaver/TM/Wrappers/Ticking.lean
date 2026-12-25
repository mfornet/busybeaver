import Busybeaver.TM.Model.Reachability

namespace TM.Wrappers.Ticking

open TM.Model

variable {M : Type _} [TM.Model M]

structure Machine (M : Type _) where
  base : M

def wrap (m : M) : Machine M := ⟨m⟩

instance : Coe M (Machine M) := ⟨wrap⟩

instance : BlankSymbol (WithBot (TM.Model.Symbol M)) := ⟨⊥⟩

abbrev WrappedConfig (M : Type _) [TM.Model M] :=
  TM.Generic.Config (TM.Model.State M) (WithBot (TM.Model.Symbol M))

instance : Inhabited (WrappedConfig M) := ⟨⟨initial, default⟩⟩

private def liftStmt :
    Nat × GStmt (TM.Model.State M) (TM.Model.Symbol M) →
      Nat × GStmt (TM.Model.State M) (WithBot (TM.Model.Symbol M))
  | (dn, GStmt.halt) => (dn, GStmt.halt)
  | (dn, GStmt.next sym dir state) => (dn, GStmt.next (sym : WithBot (TM.Model.Symbol M)) dir state)

def forgetConfig (C : WrappedConfig M) : TM.Model.Config M := {
  state := C.state
  tape := C.tape.map {
    f := WithBot.unbotD default
    map_pt' := rfl
  }
}

@[simp] lemma forgetConfig_state (C : WrappedConfig M) : (forgetConfig C).state = C.state := rfl

@[simp] lemma forgetConfig_head (C : WrappedConfig M) :
    (forgetConfig C).tape.head = WithBot.unbotD default C.tape.head := rfl

@[simp] lemma forgetConfig_default :
    forgetConfig (default : WrappedConfig M) = (default : TM.Model.Config M) := by
  rfl

instance : TM.Model (Machine M) where
  State := TM.Model.State M
  Symbol := WithBot (TM.Model.Symbol M)
  instDecEqState := inferInstance
  instDecEqSymbol := inferInstance
  instBlankSymbol := ⟨⊥⟩
  instInitialState := inferInstance
  stmt w C := liftStmt (TM.Model.stmt w.base (forgetConfig C))
  stmt_eq_of_state_head_eq w A B hstate hhead :=
    congrArg liftStmt (TM.Model.stmt_eq_of_state_head_eq w.base _ _ hstate (congrArg (WithBot.unbotD default) hhead))
  step w C :=
    match TM.Model.stmt w.base (forgetConfig C) with
    | (dn, .halt) => ⟨dn, .halted C⟩
    | (dn, .next sym dir state) =>
        ⟨dn, .continue { state, tape := C.tape.write (sym : WithBot (TM.Model.Symbol M)) |>.move dir }⟩
  step_stmt w C := by
    cases hs : TM.Model.stmt w.base (forgetConfig C) with
    | mk dn stmt => cases stmt <;> rfl
  step_zero_iff w C := by
    have hzero := TM.Model.step_zero_iff w.base (forgetConfig C)
    rw [TM.Model.step_stmt w.base (forgetConfig C)] at hzero
    cases hs : TM.Model.stmt w.base (forgetConfig C) with
    | mk dn stmt =>
      rw [hs] at hzero
      cases stmt <;> simpa using hzero

@[simp] lemma stmt_wrap (m : M) (C : WrappedConfig M) :
    TM.Model.stmt (wrap m) C = liftStmt (TM.Model.stmt m (forgetConfig C)) := rfl

lemma lastState_forget {m : M} {C : WrappedConfig M} :
    TM.Model.LastState (wrap m) C → TM.Model.LastState m (forgetConfig C) := by
  intro h
  cases hs : TM.Model.stmt m (forgetConfig C) with
  | mk dn stmt => cases stmt <;> simp [TM.Model.LastState, TM.Model.step_stmt, stmt_wrap, liftStmt, hs] at h ⊢

lemma lastState_lift {m : M} {C : WrappedConfig M} :
    TM.Model.LastState m (forgetConfig C) → TM.Model.LastState (wrap m) C := by
  intro h
  cases hs : TM.Model.stmt m (forgetConfig C) with
  | mk dn stmt => cases stmt <;> simp [TM.Model.LastState, TM.Model.step_stmt, stmt_wrap, liftStmt, hs] at h ⊢

private lemma stepBase_forget {m : M} {A B : WrappedConfig M} {n : Nat} :
    TM.Model.StepBase (wrap m) n A B →
      TM.Model.StepBase m n (forgetConfig A) (forgetConfig B) := by
  intro h
  unfold TM.Model.StepBase at h ⊢
  rw [TM.Model.step_stmt (wrap m) A] at h
  rw [TM.Model.step_stmt m (forgetConfig A)]
  cases hs : TM.Model.stmt m (forgetConfig A) with
  | mk dn stmt =>
    cases stmt with
    | halt => simp [stmt_wrap, liftStmt, hs] at h
    | next sym dir state =>
      simp only [stmt_wrap, liftStmt, hs, TM.StepResult.mk.injEq, TM.StepOutcome.continue.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [forgetConfig, Turing.Tape.map_write, Turing.Tape.map_move]

private lemma step_lift {m : M} {A : WrappedConfig M} {B : TM.Model.Config M} :
    (forgetConfig A -[m]->' B) →
      ∃ B' : WrappedConfig M, (A -[(wrap m)]->' B') ∧ forgetConfig B' = B := by
  intro h
  unfold TM.Model.Step at h
  rw [TM.Model.step_stmt m (forgetConfig A)] at h
  cases hs : TM.Model.stmt m (forgetConfig A) with
  | mk dn stmt =>
    cases stmt with
    | halt => simp [hs] at h
    | next sym dir state =>
      simp only [hs, TM.StepOutcome.continue.injEq] at h
      refine ⟨⟨state, (A.tape.write (sym : WithBot (TM.Model.Symbol M))).move dir⟩, ?_, ?_⟩
      · unfold TM.Model.Step; rw [TM.Model.step_stmt (wrap m) A]; simp [stmt_wrap, liftStmt, hs]
      · rw [← h]; simp [forgetConfig, Turing.Tape.map_write, Turing.Tape.map_move]

private lemma evstep_lift_aux {m : M} {A₀ B : TM.Model.Config M} (h : A₀ -[m]->*' B) :
    ∀ {A : WrappedConfig M}, forgetConfig A = A₀ →
      ∃ B' : WrappedConfig M, (A -[(wrap m)]->*' B') ∧ forgetConfig B' = B := by
  induction h with
  | refl => exact fun hA => ⟨_, .refl, hA⟩
  | step hAB _ IH =>
    intro A hA
    obtain ⟨B', hAB', hforgetB⟩ := step_lift (A := A) (hA.symm ▸ hAB)
    obtain ⟨C', hBC', hforgetC⟩ := IH hforgetB
    exact ⟨C', .step hAB' hBC', hforgetC⟩

lemma multistepBase_forget {m : M} {A C : WrappedConfig M} {n : Nat}
    (h : TM.Model.MultistepBase (wrap m) n A C) :
    forgetConfig A -[m]{n}->>' forgetConfig C :=
  TM.Model.MultistepBase.rec
    (motive := fun n A C _ => forgetConfig A -[m]{n}->>' forgetConfig C)
    (fun {_} => .refl)
    (fun {_ _ _ _ _} hAB _ IH => .step (stepBase_forget hAB) IH) h

lemma halts_of_wrapped_halts {m : M} {n : Nat} {C : WrappedConfig M}
    (h : TM.Model.LastState (wrap m) C ∧
      (TM.Model.MultistepBase (wrap m) n (default : WrappedConfig M) C)) :
    TM.Model.LastState m (forgetConfig C) ∧
      ((default : TM.Model.Config M) -[m]{n}->>' forgetConfig C) :=
  ⟨lastState_forget h.1, multistepBase_forget h.2⟩

lemma wrapped_halts_of_halts {m : M} :
    TM.Model.halts m (default : TM.Model.Config M) →
      TM.Model.halts (wrap m) (default : WrappedConfig M) := fun ⟨_, _, hLast, hSteps⟩ =>
  let ⟨C', hEv', hforgetC⟩ := evstep_lift_aux (A := (default : WrappedConfig M))
    (TM.Model.Multistep.to_evstep hSteps) forgetConfig_default
  let ⟨n', hSteps'⟩ := TM.Model.Machine.EvStep.to_multistep hEv'
  ⟨n', C', lastState_lift (hforgetC.symm ▸ hLast), hSteps'⟩

end TM.Wrappers.Ticking
