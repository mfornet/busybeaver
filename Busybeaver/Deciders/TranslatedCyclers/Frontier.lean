/-
Reachable frontier facts for ticking tapes.

This file captures the machine-specific invariant used by the translated cycler proof: for a
reachable ticking tape, once a cell on one side of the head is still `⊥`, every farther cell on
that side is also `⊥`.
-/
import Busybeaver.Deciders.TranslatedCyclers.Geometry

namespace Deciders.TranslatedCyclers

open TM.Model

variable {BM : Type _} [TM.Model BM]

/-- Side-prefix invariant for reachable ticking tapes. -/
def SidePrefixes (T : Turing.Tape (TickSymbol BM)) : Prop :=
  ∃ l r : Nat,
    (∀ n : Nat, T.nth (Int.negSucc n) ≠ (⊥ : TickSymbol BM) ↔ n < l) ∧
    (∀ n : Nat, T.nth (Int.ofNat (n + 1)) ≠ (⊥ : TickSymbol BM) ↔ n < r)

/--
The default ticking tape has empty non-`⊥` prefixes on both sides.

Idea:
- unfold `Turing.Tape.nth` on the default tape and check both sides directly.
-/
lemma default_has_interval :
    SidePrefixes (BM := BM) (default : Turing.Tape (TickSymbol BM)) :=
  ⟨0, 0,
    fun _ => ⟨fun h => absurd rfl h, fun h => absurd h (Nat.not_lt_zero _)⟩,
    fun _ => ⟨fun h => absurd rfl h, fun h => absurd h (Nat.not_lt_zero _)⟩⟩

/-- Writing a non-`⊥` symbol at the head preserves the side-prefix invariant. -/
lemma interval_after_write_nonbot {T : Turing.Tape (TickSymbol BM)} {sym : TickSymbol BM}
    (hT : SidePrefixes (BM := BM) T) (_hsym : sym ≠ (⊥ : TickSymbol BM)) :
    SidePrefixes (BM := BM) (T.write sym) := by
  rcases hT with ⟨l, r, hl, hr⟩
  exact ⟨l, r,
    fun n => by rw [Turing.Tape.write_nth_of_ne_zero _ _ (by intro h; cases h)]; exact hl n,
    fun n => by rw [Turing.Tape.write_nth_of_ne_zero _ _ (by intro h; cases h)]; exact hr n⟩

/-- Moving left preserves the side-prefix invariant after a non-`⊥` head write. -/
lemma interval_after_move_left {T : Turing.Tape (TickSymbol BM)}
    (hT : SidePrefixes (BM := BM) T) (h0 : T.nth 0 ≠ (⊥ : TickSymbol BM)) :
    SidePrefixes (BM := BM) (T.move .left) := by
  rcases hT with ⟨l, r, hl, hr⟩
  refine ⟨l - 1, r + 1, fun n => ?_, fun n => ?_⟩
  · rw [Turing.Tape.move_left_nth]
    exact (hl (n + 1)).trans Nat.lt_sub_iff_add_lt.symm
  · cases n with
    | zero => rw [Turing.Tape.move_left_nth]; simpa using h0
    | succ n => rw [Turing.Tape.move_left_nth]; simpa using hr n

/-- Moving right preserves the side-prefix invariant after a non-`⊥` head write. -/
lemma interval_after_move_right {T : Turing.Tape (TickSymbol BM)}
    (hT : SidePrefixes (BM := BM) T) (h0 : T.nth 0 ≠ (⊥ : TickSymbol BM)) :
    SidePrefixes (BM := BM) (T.move .right) := by
  rcases hT with ⟨l, r, hl, hr⟩
  refine ⟨l + 1, r - 1, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => rw [Turing.Tape.move_right_nth]; simpa using h0
    | succ n => rw [Turing.Tape.move_right_nth]; simpa [Int.negSucc_eq] using hl n
  · rw [Turing.Tape.move_right_nth]
    exact (hr (n + 1)).trans Nat.lt_sub_iff_add_lt.symm

/-- A wrapped `next` statement never writes `⊥` (the ticking wrapper only writes real symbols). -/
lemma stmt_next_nonbot {m : TickingMachine BM} {A : TickingConfig BM}
    {dn : Nat} {sym : TickSymbol BM} {dir : Turing.Dir} {st : TM.Model.State BM}
    (h : TM.Model.stmt m A = (dn, GStmt.next sym dir st)) :
    sym ≠ (⊥ : TickSymbol BM) := by
  cases m with
  | mk base =>
      cases hbase : TM.Model.stmt base (TM.Wrappers.Ticking.forgetConfig A) with
      | mk dn' stmt =>
          cases stmt with
          | halt =>
              change TM.Model.stmt (TM.Wrappers.Ticking.wrap base) A = _ at h
              rw [TM.Wrappers.Ticking.stmt_wrap, hbase] at h; cases h
          | next sym' dir' state' =>
              change TM.Model.stmt (TM.Wrappers.Ticking.wrap base) A = _ at h
              rw [TM.Wrappers.Ticking.stmt_wrap, hbase] at h
              cases h; exact WithBot.coe_ne_bot

/- Every reachable ticking configuration satisfies the side-prefix invariant. -/
private lemma sidePrefixes_step {m : TickingMachine BM} {A B : TickingConfig BM} {n : Nat}
    (hA : SidePrefixes (BM := BM) A.tape)
    (hAB : TM.Model.StepBase m n A B) :
    SidePrefixes (BM := BM) B.tape := by
  unfold TM.Model.StepBase at hAB
  rw [TM.Model.step_stmt m A] at hAB
  cases hstmt : TM.Model.stmt m A with
  | mk dn stmt =>
      cases stmt with
      | halt => simp [hstmt] at hAB
      | next sym dir state =>
          simp [hstmt] at hAB
          rcases hAB with ⟨rfl, rfl⟩
          have hsym := stmt_next_nonbot hstmt
          have hwrite := interval_after_write_nonbot hA hsym
          have hhead : (A.tape.write sym).nth 0 ≠ (⊥ : TickSymbol BM) := by
            rw [Turing.Tape.write_nth_zero]; exact hsym
          cases dir
          · exact interval_after_move_left hwrite hhead
          · exact interval_after_move_right hwrite hhead

/-- Every reachable ticking configuration satisfies the side-prefix invariant. -/
lemma reachable_nonbot_interval {m : TickingMachine BM} {A : TickingConfig BM} {n : Nat}
    (hA : (default : TickingConfig BM) -[m]{n}->>' A) :
    SidePrefixes (BM := BM) A.tape := by
  have h : ∀ {n} {A C : TickingConfig BM}, (A -[m]{n}->>' C) →
      SidePrefixes (BM := BM) A.tape → SidePrefixes (BM := BM) C.tape := by
    intro _ _ _ hAC
    induction hAC with
    | refl => exact id
    | step hAB _ ih => exact fun hA => ih (sidePrefixes_step hA hAB)
  exact h hA (default_has_interval (BM := BM))

/-- For reachable ticking tapes, a right-side `⊥` forces a whole right `⊥` suffix. -/
lemma reachable_bot_suffix_right {m : TickingMachine BM} {A : TickingConfig BM} {n : Nat}
    (hA : (default : TickingConfig BM) -[m]{n}->>' A)
    {k : Nat} (hbot : A.tape.nth (Int.ofNat (k + 1)) = (⊥ : TickSymbol BM)) :
    ∀ j : Nat, k ≤ j → A.tape.nth (Int.ofNat (j + 1)) = (⊥ : TickSymbol BM) := by
  rcases reachable_nonbot_interval (BM := BM) hA with ⟨_, r, _, hr⟩
  intro j hj
  by_contra hj'
  exact ((hr k).2 (lt_of_le_of_lt hj ((hr j).1 hj'))) hbot

/-- For reachable ticking tapes, a left-side `⊥` forces a whole left `⊥` suffix. -/
lemma reachable_bot_suffix_left {m : TickingMachine BM} {A : TickingConfig BM} {n : Nat}
    (hA : (default : TickingConfig BM) -[m]{n}->>' A)
    {k : Nat} (hbot : A.tape.nth (Int.negSucc k) = (⊥ : TickSymbol BM)) :
    ∀ j : Nat, k ≤ j → A.tape.nth (Int.negSucc j) = (⊥ : TickSymbol BM) := by
  rcases reachable_nonbot_interval (BM := BM) hA with ⟨l, _, hl, _⟩
  intro j hj
  by_contra hj'
  exact ((hl k).2 (lt_of_le_of_lt hj ((hl j).1 hj'))) hbot

/-- `Int`-indexed right cascade: a `⊥` at a positive cell forces `⊥` everywhere further right. -/
lemma reachable_bot_mono_right {m : TickingMachine BM} {A : TickingConfig BM} {n : Nat}
    (hA : (default : TickingConfig BM) -[m]{n}->>' A)
    {a b : Int} (ha : 1 ≤ a) (hab : a ≤ b) (hbot : A.tape.nth a = (⊥ : TickSymbol BM)) :
    A.tape.nth b = (⊥ : TickSymbol BM) := by
  obtain ⟨ka, rfl⟩ : ∃ ka : Nat, a = Int.ofNat (ka + 1) :=
    ⟨(a - 1).toNat, by rw [Int.ofNat_eq_natCast]; omega⟩
  obtain ⟨kb, rfl⟩ : ∃ kb : Nat, b = Int.ofNat (kb + 1) :=
    ⟨(b - 1).toNat, by rw [Int.ofNat_eq_natCast]; omega⟩
  exact reachable_bot_suffix_right hA hbot kb (Nat.le_of_succ_le_succ (Int.ofNat_le.mp hab))

/-- `Int`-indexed left cascade: a `⊥` at a negative cell forces `⊥` everywhere further left. -/
lemma reachable_bot_mono_left {m : TickingMachine BM} {A : TickingConfig BM} {n : Nat}
    (hA : (default : TickingConfig BM) -[m]{n}->>' A)
    {a b : Int} (ha : a ≤ -1) (hab : b ≤ a) (hbot : A.tape.nth a = (⊥ : TickSymbol BM)) :
    A.tape.nth b = (⊥ : TickSymbol BM) := by
  obtain ⟨ka, rfl⟩ : ∃ ka : Nat, a = Int.negSucc ka :=
    ⟨(-a - 1).toNat, by rw [Int.negSucc_eq]; omega⟩
  obtain ⟨kb, rfl⟩ : ∃ kb : Nat, b = Int.negSucc kb :=
    ⟨(-b - 1).toNat, by rw [Int.negSucc_eq]; omega⟩
  exact reachable_bot_suffix_left hA hbot kb (by rw [Int.negSucc_eq, Int.negSucc_eq] at hab; omega)

/-- The write determined by a non-halting tick is never `⊥`. -/
lemma writeOfTick_ne_bot_of_next {m : TickingMachine BM} {t : Tick BM}
    {dn : Nat} {sym : TickSymbol BM} {dir : Turing.Dir} {st : TM.Model.State BM}
    (h : stmtOfTick m t = (dn, GStmt.next sym dir st)) :
    writeOfTick m t ≠ (⊥ : TickSymbol BM) := by
  simp only [writeOfTick, h]
  exact stmt_next_nonbot (A := configOfTick t) h

end Deciders.TranslatedCyclers
