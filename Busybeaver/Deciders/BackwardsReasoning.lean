-- TODO: Rewrite in terms of TM.Model rather than TM.Machine
import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability
import Busybeaver.Transition
import Busybeaver.Deciders.BoundExplore

/-!
Backwards reasonning.

Here again, this is heavily inspired by busycoq.
https://github.com/meithecatte/busycoq/blob/master/verify/BackwardsReasoning.v
-/

open TM.Table

namespace TM.Table.Machine

/-- Underspecified tape for backward steps -/
abbrev SymbolicTape s := Turing.Tape (WithTop (Symbol s))

abbrev LawfulSymbolicTape s := { T: SymbolicTape s // T.head ≠ ⊤ }

section

variable (T: LawfulSymbolicTape s)

def LawfulSymbolicTape.left := T.val.left
def LawfulSymbolicTape.right := T.val.right

def LawfulSymbolicTape.head: Symbol s := WithTop.untop T.val.head T.prop

def LawfuleSymbolicTape.write (sym: Symbol s): LawfulSymbolicTape s :=
  ⟨T.val.write sym, by simp [Turing.Tape.write]⟩

end

def SymbolicTape.match (T T': SymbolicTape s): Prop :=
  ∀i, T.nth i = ⊤ ∨ T.nth i = T'.nth i

@[simp]
lemma SymbolicTape.match.refl {T: SymbolicTape s}: T.match T :=
  fun _ => Or.inr rfl

local notation T " ⊨ " T' => SymbolicTape.match T T'

/-- Config for backward steps -/
structure SymbolicConfig (l s) where
  state: Label l
  tape: LawfulSymbolicTape s
deriving DecidableEq

instance: Inhabited (SymbolicConfig l s) := ⟨{
  state := default,
  tape := ⟨{ head := ↑(default: Symbol s), left := default, right := default }, by simp⟩
}⟩

section PrettyPrint
open Std.Format Lean

unsafe instance: Repr (SymbolicConfig l s) := ⟨λ cfg _ ↦
  let leftrepr := (Quot.unquot cfg.tape.left).reverse.map repr
  let rightrepr := (Quot.unquot cfg.tape.right).map repr
  Std.Format.joinSep leftrepr " " ++ s!" {Char.ofNat <| cfg.state + 'A'.toNat}>{repr cfg.tape.head} " ++ Std.Format.joinSep rightrepr " "⟩

end PrettyPrint

def SymbolicConfig.matchesConfig (C: SymbolicConfig l s) (C': Config l s): Prop :=
  C.state == C'.state ∧ (∀i, C.tape.val.nth i = ⊤ ∨ C.tape.val.nth i = C'.tape.nth i)

def SymbolicConfig.from_trans (lab: Label l) (sym: Symbol s): SymbolicConfig l s := {
  state := lab,
  tape := ⟨{ head := sym, left := default, right := default }, by simp⟩
}

def symbolic_halting (M: Machine l s): Finset (SymbolicConfig l s) :=
  M.halting_trans.image λ ⟨lab, sym⟩ ↦ SymbolicConfig.from_trans lab sym

lemma symbolic_halting.is_last_state {M: Machine l s} {C: Config l s} (hC: M.LastState C):
  (SymbolicConfig.from_trans C.state C.tape.head) ∈ symbolic_halting M := by
  simp only [symbolic_halting, Finset.mem_image, Prod.exists]
  exact ⟨C.state, C.tape.head, by simpa [Machine.LastState] using hC, rfl⟩

@[simp]
lemma SymbolicConfig.from_trans.matches {C: Config l s}:
  SymbolicConfig.from_trans C.state C.tape.head |>.matchesConfig C :=
  ⟨beq_self_eq_true _, fun
    | .ofNat 0 => Or.inr rfl
    | .ofNat (_ + 1) => Or.inl rfl
    | .negSucc _ => Or.inl rfl⟩

/--
Tries to apply `M L S` backwards if possible, returning the resulting symbolic configuration.
-/
def matchingConfig? (M: Machine l s) (C: SymbolicConfig l s) (L: Label l) (S: Symbol s): Option (SymbolicConfig l s) :=
  match M.get L S with
  | .halt => .none
  | .next sym' dir lab' =>
    /-
    We are in this configuration (assuming dir = .right wlog)
                C.tape
    ... Cm.head C.head ...

    For it to be consistent to have applied the M L S configuration, we need to do the following
    modification

        L                    lab'
    ... S _ ...  -> ... sym' ____ ...
    -/
    let Cm := (C.tape.val.move dir.other)
    if lab' = C.state ∧ (Cm.head = sym' ∨ Cm.head = ⊤) then
      .some { state := L, tape := ⟨Cm.write S, by simp [Turing.Tape.write]⟩}
    else
      -- This is BR contradiction case
      .none


lemma matchingConfig?.correct {C C': Config l s} {Cs: SymbolicConfig l s}
  (hC: C -[M]-> C') (hC': Cs.matchesConfig C'): ∃C₀ ∈ matchingConfig? M Cs C.state C.tape.head, C₀.matchesConfig C :=
by
  obtain ⟨sym, dir, hM, hCt⟩ := Machine.step.some_rev hC
  obtain ⟨Csh, Cst⟩ := hC'
  simp at Csh
  simp [matchingConfig?, hM, Csh, and_assoc]
  refine ⟨?_, by simp, ?_⟩
  · cases dir <;>
      [ rcases Cst 1 with Cst | Cst;
        rcases Cst (.negSucc 0) with Cst | Cst ] <;>
      simp_all [Turing.Dir.other, Turing.Tape.move, Turing.Tape.nth, Turing.Tape.write]
  · simp
    intro i
    split
    · rename_i heq; cases heq; simp
    · rename_i heq
      rw [hCt] at Cst
      cases dir <;> simp only [Turing.Dir.other]
      · simpa [heq] using Cst (i + 1)
      · simpa [heq] using Cst (i - 1)

def backward_step (M: Machine l s) (C: SymbolicConfig l s): Multiset (SymbolicConfig l s):=
    Finset.univ (α:=Label l × Symbol s) |>.val.filterMap (λ ⟨L, S⟩ ↦ matchingConfig? M C L S)

@[simp]
lemma Multiset.filterMap_zero {S: Multiset α}: (S.filterMap f = 0) ↔ ∀ a ∈ S, f a = .none := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S IH =>
    cases fA : f a with
    | none => simp [Multiset.filterMap_cons_none _ _ fA, fA, IH]
    | some b => simp [Multiset.filterMap_cons_some _ _ _ fA, fA]

lemma backward_step.correct {C C': Config l s} {Cs: SymbolicConfig l s}
    (hC: C -[M]-> C') (hC': Cs.matchesConfig C'): ∃C₀ ∈ backward_step M Cs, C₀.matchesConfig C := by
  obtain ⟨C₀, hC₀, hm⟩ := matchingConfig?.correct hC hC'
  exact ⟨C₀, by simp [backward_step]; exact ⟨C.state, C.tape.head, hC₀⟩, hm⟩

lemma backward_step.empty_step {C: SymbolicConfig l s} (h: backward_step M C = ∅) (hCC': C.matchesConfig C'): ¬(A -[M]-> C') := by
  intro hAC'
  obtain ⟨C₀, hmem, _⟩ := backward_step.correct hAC' hCC'
  simp [h] at hmem

def Multiset.all (S: Multiset α): (α → Bool) → Bool :=
  Quotient.liftOn S List.all fun _ _ hAB => by
    ext f
    induction hAB with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Bool.and_left_comm]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp]
theorem Multiset.all.empty: Multiset.all 0 f = true := rfl

@[simp]
theorem Multiset.all.cons {S: Multiset α}: Multiset.all (a ::ₘ S) f = true ↔ f a && Multiset.all S f :=
  Quotient.inductionOn S fun _ => Iff.rfl

@[simp]
theorem Multiset.all.true {S: Multiset α}: Multiset.all S f = true ↔ ∀ a ∈ S, f a = true :=
  Quotient.inductionOn S fun _ => by simp [Multiset.all]

def Finset.all (S: Finset α): (α → Bool) → Bool := Multiset.all S.val

@[simp]
lemma Finset.all.true {S: Finset α}: Finset.all S f = true ↔ ∀ a ∈ S, f a = true :=
  Multiset.all.true

def backwardReason (bound: ℕ) (M: Machine l s) (C: SymbolicConfig l s): Bool :=
match bound with
| 0 => .false
| n + 1 => Multiset.all (backward_step M C) (λ C ↦ backwardReason n M C)

theorem backwardReason.correct {C C': Config l s} {Cs: SymbolicConfig l s}
    (hCs: Cs.matchesConfig C') (hBw: backwardReason bound M Cs):
    ¬C -[M]{bound}-> C' := by
  induction bound generalizing C' Cs with
  | zero => cases hBw
  | succ n IH =>
    intro hC
    rw [backwardReason, Multiset.all.true] at hBw
    obtain ⟨C₀, hCC₀, hC₀⟩ := hC.split
    obtain ⟨Cbw, hCbwi, hCbwm⟩ := backward_step.correct hC₀.single' hCs
    exact IH hCbwm (hBw Cbw hCbwi) hCC₀

end Machine

open Machine

def backwardsReasoningDecider (bound: ℕ) (M: Machine l s): HaltM M Unit := do
  let ⟨_, prf⟩ ← boundedExplore bound M
  if h: Finset.all (symbolic_halting M) (backwardReason bound M) then
    .loops_prf fun ⟨n, C, Cl, Cr⟩ => by
      rw [Finset.all.true] at h
      have hn : bound ≤ n := halts_in.within ⟨C, Cl, Cr⟩ prf
      rw [(Nat.sub_eq_iff_eq_add hn).mp rfl] at Cr
      obtain ⟨_, _, hCont⟩ := Cr.split
      exact backwardReason.correct SymbolicConfig.from_trans.matches
        (h _ (symbolic_halting.is_last_state Cl)) hCont
  else
    .unknown ()
