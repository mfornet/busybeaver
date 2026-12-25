import Busybeaver.Deciders.BoundExplore
import Busybeaver.Deciders.FAR
import Busybeaver.Deciders.Loop1
import Busybeaver.Deciders.NGramCPS
import Busybeaver.Deciders.RepWL
import Busybeaver.Deciders.WFAR
import Busybeaver.Enumerate.Perm
import Busybeaver.Enumerate.Symmetry
import Busybeaver.TM.Table.Parse
import Busybeaver.Deciders.Skelet.EvStepTactics
import Busybeaver.Deciders.Skelet.Skelet10
import Busybeaver.Deciders.Skelet.Skelet15
import Busybeaver.Deciders.Skelet.Skelet17
import Busybeaver.Deciders.Skelet.Skelet26
import Busybeaver.Deciders.Skelet.Skelet33
import Busybeaver.Deciders.Skelet.Skelet34
import Busybeaver.Deciders.Skelet.Skelet35
import Busybeaver.Deciders.Skelet.Skelet1Backend
import Busybeaver.Deciders.Skelet.TapeCalc

/-!
Executable support for the BB(5) table-based layer.

The Coq BB5 proof uses a small generic pipeline followed by a lookup table for
machines requiring custom parameters, verifiers, or individual nonhalting
arguments.  This file defines the Lean-side shape of that table and the
algorithmic evaluator for the entries we already have executable support for.

The large Coq parameter lists are intentionally not copied here by hand.  They
are generated into `Entry` values by `scripts/generate_bb5_table.py`.
-/

open TM.Table

namespace Deciders.BB5Table

inductive EntryDecider where
  | nGram : (history : ℕ) → (len : ℕ) → (bound : ℕ) → EntryDecider
  | nGramLRU : (len : ℕ) → (bound : ℕ) → EntryDecider
  | repWL : (len : ℕ) → (threshold : ℕ) → (maxT : ℕ) → (bound : ℕ) → EntryDecider
  | halt : (bound : ℕ) → EntryDecider
  | loop1 : (bound : ℕ) → EntryDecider
  | far : (states : ℕ) → (dfa : List (ℕ × ℕ)) → EntryDecider
  | wfar :
      (maxD : ℕ) →
      (leftStates : ℕ) → (left : List ((ℕ × Int) × (ℕ × Int))) →
      (rightStates : ℕ) → (right : List ((ℕ × Int) × (ℕ × Int))) →
      (bound : ℕ) → EntryDecider
  | sporadic : EntryDecider
  | unsupported : String → EntryDecider
deriving DecidableEq, Repr

abbrev Entry := String × EntryDecider
abbrev Table := Std.HashMap String EntryDecider

/-!
## Sporadic holdout machines

The Coq BB5 proof closes a handful of machines that no algorithmic decider in
the pipeline can handle — the "sporadic" holdouts — each with its own hand-built
non-halting argument.  We mirror that structure: every holdout is a concrete
machine paired with its own `…_nonHalting` theorem.

These theorems carry the real mathematical content. Unlike a single
`∀ M, ¬M.halts` placeholder (which is *false* as stated, since halting BB(5)
machines exist), each proves a statement about one specific machine. The proofs
are imported from the individual `Deciders.Skelet` modules.
-/

def sporadicMachine0 : Machine 4 1 := mach["1RB0LE_1RC1RB_1RD1LC_0LE0RB_---1LA"]

/-!
### Non-halting proof for `sporadicMachine0`

`1RB0LE_1RC1RB_1RD1LC_0LE0RB_---1LA` is a quadratic-growth counter.  It bounces
between a left edge (state `C` reading the leftmost blank) and a right edge,
adding one `1` to a left block and one `10` to a right `(10)^r` tail per visit.

We close it with a two-parameter family `F m r` (state `C`, left `1^m`, right
`1^(2m+r+4) 0 (10)^r`) that is closed under single "bounces": `F m (r+1)` reaches
`F (m+1) r`, and the carry `F m 0` reaches `F 0 (m+1)`.  Both are a *constant*
number of block sweeps, so the `ClosedSet` machinery supplies all the induction.
-/
namespace SM0
open Turing

abbrev M : Machine 4 1 := sporadicMachine0

-- Transition lemmas (A=0, B=1, C=2, D=3, E=4).
lemma gA0 : M.get 0 0 = .next 1 .right 1 := rfl
lemma gA1 : M.get 0 1 = .next 0 .left 4 := rfl
lemma gB0 : M.get 1 0 = .next 1 .right 2 := rfl
lemma gB1 : M.get 1 1 = .next 1 .right 1 := rfl
lemma gC0 : M.get 2 0 = .next 1 .right 3 := rfl
lemma gC1 : M.get 2 1 = .next 1 .left 2 := rfl
lemma gD1 : M.get 3 1 = .next 0 .right 1 := rfl
lemma gE1 : M.get 4 1 = .next 1 .left 0 := rfl
-- Blank-edge transitions (head reading the blank `default`).
lemma gA0d : M.get 0 default = .next 1 .right 1 := rfl
lemma gB0d : M.get 1 default = .next 1 .right 2 := rfl
lemma gC0d : M.get 2 default = .next 1 .right 3 := rfl
lemma gD0d : M.get 3 default = .next 0 .left 4 := rfl

/-- The `(10)^r` right-tail of the counter configuration (as a `ListBlank`). -/
def tp : ℕ → ListBlank (Symbol 1)
  | 0 => ∅
  | r + 1 => ListBlank.cons 1 (ListBlank.cons 0 (tp r))

/-- The counter family `F m r`: state C, left `1^m`, right `1^(2m+r+4) 0 (10)^r`. -/
def F (m r : ℕ) : Config 4 1 :=
  ⟨2, Tape.mk' (List.replicate m (1 : Symbol 1) ++ (∅ : ListBlank (Symbol 1)))
      (ListBlank.cons 0 (List.replicate (2 * m + r + 4) (1 : Symbol 1) ++ ListBlank.cons 0 (tp r)))⟩

/-- Abbreviation: `1^n` prepended to a `ListBlank`. -/
abbrev Bl (n : ℕ) (L : ListBlank (Symbol 1)) : ListBlank (Symbol 1) :=
  List.replicate n (1 : Symbol 1) ++ L

local notation "𝟙" => (1 : Symbol 1)
local notation "𝟘" => (0 : Symbol 1)

lemma cons_zero_empty : ListBlank.cons (0 : Symbol 1) ∅ = ∅ :=
  ListBlank.cons_default_empty

/-- The zigzag accumulator (with writes `1`, `0`) collapses to the `0 :: (10)^k` tail. -/
lemma zztp : ∀ k, zigzagAcc (1 : Symbol 1) 0 k ∅ = ListBlank.cons 0 (tp k)
  | 0 => cons_zero_empty.symm
  | k + 1 => by simp only [zigzagAcc, tp, zztp k]

/-- One bounce: `F m (r+1)` reaches `F (m+1) r` (left edge → left edge). -/
lemma bounce (m r : ℕ) : F m (r + 1) -[M]->+ F (m + 1) r := by
  set N1 := 2 * m + r + 4
  have chain :=
    (((((Machine.Multistep.single (step_right_mk' gC0 (Bl m ∅) (Bl (N1 + 1) (ListBlank.cons 𝟘 (tp (r + 1)))))).trans
      (Machine.Multistep.single (step_right_mk' gD1 (ListBlank.cons 𝟙 (Bl m ∅)) (Bl N1 (ListBlank.cons 𝟘 (tp (r + 1))))))).trans
      (right_run gB1 N1 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl m ∅))) (ListBlank.cons 𝟘 (tp (r + 1))))).trans
      (Machine.Multistep.single (step_right_mk' gB0 (Bl N1 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl m ∅)))) (tp (r + 1))))).trans
      (left_run gC1 (N1 + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl m ∅))) (ListBlank.cons 𝟘 (tp r)))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟘) gC1 (ListBlank.cons 𝟙 (Bl m ∅)) (Bl (N1 + 1) (ListBlank.cons 𝟘 (tp r)))))
  have hsrc : F m (r + 1) = (⟨2, Tape.mk' (Bl m ∅)
      (ListBlank.cons 𝟘 (Bl (N1 + 1) (ListBlank.cons 𝟘 (tp (r + 1)))))⟩ : Config 4 1) := by
    unfold F; rw [show 2 * m + (r + 1) + 4 = N1 + 1 by omega]
  have htgt : F (m + 1) r = (⟨2, Tape.mk' (ListBlank.cons 𝟙 (Bl m ∅))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (N1 + 1) (ListBlank.cons 𝟘 (tp r)))))⟩
      : Config 4 1) := by
    unfold F; rw [show 2 * (m + 1) + r + 4 = N1 + 1 + 1 by omega]; rfl
  rw [hsrc, htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The carry: `F m 0` reaches `F 0 (m+1)` (left edge → right edge → left edge). -/
lemma reset (m : ℕ) : F m 0 -[M]->+ F 0 (m + 1) := by
  have hf := step_left_blank (l₀ := 𝟙) gD0d
      (ListBlank.cons 𝟙 (Bl (2 * m + 3) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl m ∅)))))
  rw [cons_zero_empty] at hf
  have chain := ((((((((((Machine.Multistep.single
      (step_right_mk' gC0 (Bl m ∅) (Bl (2 * m + 4) (ListBlank.cons 𝟘 (tp 0))))).trans
      (Machine.Multistep.single (step_right_mk' gD1 (ListBlank.cons 𝟙 (Bl m ∅)) (Bl (2 * m + 3) (ListBlank.cons 𝟘 (tp 0)))))).trans
      (right_run gB1 (2 * m + 3) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl m ∅))) (ListBlank.cons 𝟘 (tp 0)))).trans
      (Machine.Multistep.single (step_right_mk' gB0 (Bl (2 * m + 3) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl m ∅)))) (tp 0)))).trans
      (Machine.Multistep.single (step_right_blank gC0d (ListBlank.cons 𝟙 (Bl (2 * m + 3) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl m ∅)))))))).trans
      (Machine.Multistep.single hf)).trans
      (zigzag gE1 gA1 (m + 2) 𝟘 (ListBlank.cons 𝟙 (Bl m ∅)) (∅ : ListBlank (Symbol 1)))).trans
      (Machine.Multistep.single (step_right_mk' gA0 (ListBlank.cons 𝟙 (Bl m ∅)) (ListBlank.cons 𝟙 (zigzagAcc 1 0 (m + 2) ∅))))).trans
      (Machine.Multistep.single (step_right_mk' gB1 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (Bl m ∅))) (zigzagAcc 1 0 (m + 2) ∅)))).trans
      (Machine.Multistep.single (step_right_mk' gB0 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (Bl m ∅)))) (ListBlank.cons 𝟙 (zigzagAcc 1 0 (m + 1) ∅))))).trans
      (left_run gC1 (m + 4) (∅ : ListBlank (Symbol 1)) (zigzagAcc 1 0 (m + 1) ∅)) |>.trans
      (Machine.Multistep.single (step_left_edge gC1 (Bl (m + 4) (zigzagAcc 1 0 (m + 1) ∅))))
  have htgt : (⟨2, Tape.mk' ∅
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (m + 4) (zigzagAcc 1 0 (m + 1) ∅))))⟩ : Config 4 1)
      = F 0 (m + 1) := by
    unfold F; rw [Nat.mul_zero, Nat.zero_add, ← zztp]; rfl
  rw [← htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The initial configuration reaches the base case `F 0 0` of the counter family. -/
lemma enters : init -[M]->* F 0 0 := by
  change (⟨0, Tape.mk' ∅ ∅⟩ : Config 4 1) -[M]->* F 0 0
  have htgt : F 0 0 = (⟨2, Tape.mk' ∅ (ListBlank.cons 𝟘 (Bl 4 ∅))⟩ : Config 4 1) := by
    unfold F; simp only [tp, cons_zero_empty]; rfl
  rw [htgt]
  evchain step_right_blank gA0d _, step_right_blank gB0d _, step_right_blank gC0d _,
    step_left_blank (l₀ := 𝟙) gD0d _
  rw [cons_zero_empty]
  evsteps step_left_mk' (l₀ := 𝟙) gE1 _ _, step_left_mk' (l₀ := 𝟙) gA1 _ _,
    step_left_edge gE1 _, step_right_mk' gA0 _ _, step_right_mk' gB1 _ _,
    step_right_mk' gB0 _ _, step_left_mk' (l₀ := 𝟙) gC1 _ _,
    step_left_mk' (l₀ := 𝟙) gC1 _ _, step_left_mk' (l₀ := 𝟙) gC1 _ _, step_left_edge gC1 _

theorem nonHalting : ¬ M.halts init :=
  ClosedSet.nonHalting (p := fun C => ∃ m r, C = F m r) ⟨fun ⟨_, m, r, hr⟩ => by
    subst hr
    cases r with
    | zero => exact ⟨⟨F 0 (m + 1), 0, m + 1, rfl⟩, reset m⟩
    | succ r => exact ⟨⟨F (m + 1) r, m + 1, r, rfl⟩, bounce m r⟩,
    ⟨F 0 0, 0, 0, rfl⟩, enters⟩

end SM0

theorem sporadicMachine0_nonHalting : ¬ sporadicMachine0.halts init := SM0.nonHalting

def sporadicMachine1 : Machine 4 1 := mach["1RB1RA_1RC1LB_0LD0RA_1RA1LE_---0LD"]

/-!
### Non-halting proof for `sporadicMachine1`

`1RB1RA_1RC1LB_0LD0RA_1RA1LE_---0LD` is another quadratic-growth counter.  It
maintains a configuration `F a r` (state `B`, left `1^a`, right
`0 1^(2a+r+3) (01)^r`) closed under two kinds of "bounces":

* a *subbounce* `F a (r+1) → F (a+1) r` consumes one `(01)` pair from the right
  tail and grows the central `1`-block by one, and
* a *finish* `F a 0 → F 0 (a+1)` runs the head to the right edge, plants two new
  cells, then zig-zags left rebuilding the `(01)`-tail.

Both are a *constant* number of block sweeps, so `ClosedSet` supplies the
induction.  (Structurally this mirrors `SM0`: subbounce ≈ bounce, finish ≈
reset.)
-/
namespace SM1
open Turing

abbrev M : Machine 4 1 := sporadicMachine1

-- Transition lemmas (A=0, B=1, C=2, D=3, E=4).
lemma gA0 : M.get 0 0 = .next 1 .right 1 := rfl
lemma gA1 : M.get 0 1 = .next 1 .right 0 := rfl
lemma gB0 : M.get 1 0 = .next 1 .right 2 := rfl
lemma gB1 : M.get 1 1 = .next 1 .left 1 := rfl
lemma gC1 : M.get 2 1 = .next 0 .right 0 := rfl
lemma gD0 : M.get 3 0 = .next 1 .right 0 := rfl
lemma gD1 : M.get 3 1 = .next 1 .left 4 := rfl
lemma gE1 : M.get 4 1 = .next 0 .left 3 := rfl
-- Blank-edge transitions (head reading the blank `default`).
lemma gA0d : M.get 0 default = .next 1 .right 1 := rfl
lemma gB0d : M.get 1 default = .next 1 .right 2 := rfl
lemma gC0d : M.get 2 default = .next 0 .left 3 := rfl

local notation "𝟙" => (1 : Symbol 1)
local notation "𝟘" => (0 : Symbol 1)

/-- The `(01)^r` right-tail of the counter configuration (as a `ListBlank`). -/
def tl : ℕ → ListBlank (Symbol 1)
  | 0 => ∅
  | r + 1 => ListBlank.cons 0 (ListBlank.cons 1 (tl r))

/-- Abbreviation: `1^n` prepended to a `ListBlank`. -/
abbrev Bl (n : ℕ) (L : ListBlank (Symbol 1)) : ListBlank (Symbol 1) :=
  List.replicate n (1 : Symbol 1) ++ L

/-- The counter family `F a r`: state B, left `1^a`, right `0 1^(2a+r+3) (01)^r`. -/
def F (a r : ℕ) : Config 4 1 :=
  ⟨1, Tape.mk' (Bl a ∅)
      (ListBlank.cons 0 (Bl (2 * a + r + 3) (tl r)))⟩

lemma cons_zero_empty : ListBlank.cons (0 : Symbol 1) ∅ = ∅ :=
  ListBlank.cons_default_empty

/-- The zigzag accumulator (with writes `0`, `1`) collapses to the `0 :: (01)^k` tail. -/
lemma ztl : ∀ k,
    ListBlank.cons (0 : Symbol 1) (zigzagAcc (0 : Symbol 1) 1 k (ListBlank.cons 1 ∅)) = tl (k + 1)
  | 0 => rfl
  | k + 1 => by simp only [zigzagAcc, tl, ztl k]

/-- One subbounce: `F a (r+1)` reaches `F (a+1) r` (consume one `(01)` pair). -/
lemma subbounce (a r : ℕ) : F a (r + 1) -[M]->+ F (a + 1) r := by
  set N := 2 * a + r + 3
  have chain :=
    (((((Machine.Multistep.single (step_right_mk' gB0 (Bl a ∅) (Bl (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r)))))).trans
      (Machine.Multistep.single (step_right_mk' gC1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r))))))).trans
      (right_run gA1 N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r))))).trans
      (Machine.Multistep.single (step_right_mk' gA0 (Bl N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))) (ListBlank.cons 𝟙 (tl r))))).trans
      (left_run gB1 (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (tl r))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟘) gB1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl (N + 1) (tl r))))
  have hsrc : F a (r + 1) = (⟨1, Tape.mk' (Bl a ∅)
      (ListBlank.cons 𝟘 (Bl (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r)))))⟩ : Config 4 1) := by
    unfold F; rw [show 2 * a + (r + 1) + 3 = N + 1 by omega]; rfl
  have htgt : F (a + 1) r = (⟨1, Tape.mk' (ListBlank.cons 𝟙 (Bl a ∅))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (N + 1) (tl r))))⟩ : Config 4 1) := by
    unfold F; rw [show 2 * (a + 1) + r + 3 = N + 2 by omega]; rfl
  rw [hsrc, htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The finish: `F a 0` reaches `F 0 (a+1)` (right edge → zigzag back to left edge). -/
lemma finish (a : ℕ) : F a 0 -[M]->+ F 0 (a + 1) := by
  have hf := step_left_blank (l₀ := 𝟙) gC0d
      (ListBlank.cons 𝟙 (Bl (2 * a + 2) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))))
  rw [cons_zero_empty] at hf
  have chain := ((((((((((Machine.Multistep.single
      (step_right_mk' gB0 (Bl a ∅) (Bl (2 * a + 3) (∅ : ListBlank (Symbol 1))))).trans
      (Machine.Multistep.single (step_right_mk' gC1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl (2 * a + 2) (∅ : ListBlank (Symbol 1)))))).trans
      (right_run gA1 (2 * a + 2) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (∅ : ListBlank (Symbol 1)))).trans
      (Machine.Multistep.single (step_right_blank gA0d (Bl (2 * a + 2) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))))))).trans
      (Machine.Multistep.single (step_right_blank gB0d (ListBlank.cons 𝟙 (Bl (2 * a + 2) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))))))).trans
      (Machine.Multistep.single hf)).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟙) gD1 (Bl (2 * a + 2) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))) (∅ : ListBlank (Symbol 1))))).trans
      (zigzag gE1 gD1 (a + 1) 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)) (ListBlank.cons 𝟙 ∅))).trans
      (Machine.Multistep.single (step_right_mk' gD0 (ListBlank.cons 𝟙 (Bl a ∅)) (ListBlank.cons 𝟘 (zigzagAcc 𝟘 1 (a + 1) (ListBlank.cons 𝟙 ∅)))))).trans
      (Machine.Multistep.single (step_right_mk' gA0 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (Bl a ∅))) (zigzagAcc 𝟘 1 (a + 1) (ListBlank.cons 𝟙 ∅))))).trans
      (left_run gB1 (a + 3) (∅ : ListBlank (Symbol 1)) (ListBlank.cons 𝟘 (zigzagAcc 𝟘 1 a (ListBlank.cons 𝟙 ∅)))) |>.trans
      (Machine.Multistep.single (step_left_edge gB1 (Bl (a + 3) (ListBlank.cons 𝟘 (zigzagAcc 𝟘 1 a (ListBlank.cons 𝟙 ∅))))))
  have htgt : (⟨1, Tape.mk' (∅ : ListBlank (Symbol 1))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (a + 3) (ListBlank.cons 𝟘 (zigzagAcc 𝟘 1 a (ListBlank.cons 𝟙 ∅))))))⟩
      : Config 4 1) = F 0 (a + 1) := by
    unfold F; rw [Nat.mul_zero, Nat.zero_add, ← ztl a]; rfl
  rw [← htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The initial configuration reaches the base case `F 0 0` of the counter family. -/
lemma enters : init -[M]->* F 0 0 := by
  change (⟨0, Tape.mk' ∅ ∅⟩ : Config 4 1) -[M]->* F 0 0
  have htgt : F 0 0 = (⟨1, Tape.mk' (∅ : ListBlank (Symbol 1))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 ∅))))⟩ : Config 4 1) := by
    unfold F; simp only [tl]; rfl
  rw [htgt]
  evchain step_right_blank gA0d _, step_right_blank gB0d _, step_left_blank (l₀ := 𝟙) gC0d _
  rw [cons_zero_empty]
  evsteps step_left_mk' (l₀ := 𝟙) gD1 _ _, step_left_edge gE1 _, step_right_mk' gD0 _ _,
    step_right_mk' gA0 _ _, step_left_mk' (l₀ := 𝟙) gB1 _ _,
    step_left_mk' (l₀ := 𝟙) gB1 _ _, step_left_edge gB1 _

theorem nonHalting : ¬ M.halts init :=
  ClosedSet.nonHalting (p := fun C => ∃ a r, C = F a r) ⟨fun ⟨_, a, r, hr⟩ => by
    subst hr
    cases r with
    | zero => exact ⟨⟨F 0 (a + 1), 0, a + 1, rfl⟩, finish a⟩
    | succ r => exact ⟨⟨F (a + 1) r, a + 1, r, rfl⟩, subbounce a r⟩,
    ⟨F 0 0, 0, 0, rfl⟩, enters⟩

end SM1

theorem sporadicMachine1_nonHalting : ¬ sporadicMachine1.halts init := SM1.nonHalting

def sporadicMachine2 : Machine 4 1 := mach["1RB1RE_1LC1RB_0RA0LD_1LB1LD_---0RA"]

/-!
### Non-halting proof for `sporadicMachine2`

`1RB1RE_1LC1RB_0RA0LD_1LB1LD_---0RA` is a quadratic counter whose left side
carries a *comb* of `(01)` pairs.  We track the family `K q j` (state B reading a
`0`, left `1^(2q+j+1) (01)^j`, right `1^q`) closed under:

* a *subbounce* `K q (j+1) → K (q+1) j` that dives left, absorbs the first comb
  pair into the central block, and bounces back (only `left_run`/`right_run`), and
* a *reset* `K q 0 → K 0 (q+1)` that runs to the left edge and rebuilds a fresh
  comb of `q+1` pairs on the way back right (an A/E zig-zag).
-/
namespace SM2
open Turing

abbrev M : Machine 4 1 := sporadicMachine2

-- Transition lemmas (A=0, B=1, C=2, D=3, E=4).
lemma gA0 : M.get 0 0 = .next 1 .right 1 := rfl
lemma gA1 : M.get 0 1 = .next 1 .right 4 := rfl
lemma gB0 : M.get 1 0 = .next 1 .left 2 := rfl
lemma gB1 : M.get 1 1 = .next 1 .right 1 := rfl
lemma gC0 : M.get 2 0 = .next 0 .right 0 := rfl
lemma gC1 : M.get 2 1 = .next 0 .left 3 := rfl
lemma gD0 : M.get 3 0 = .next 1 .left 1 := rfl
lemma gD1 : M.get 3 1 = .next 1 .left 3 := rfl
lemma gE1 : M.get 4 1 = .next 0 .right 0 := rfl
-- Blank-edge transitions (head reading the blank `default`).
lemma gA0d : M.get 0 default = .next 1 .right 1 := rfl
lemma gB0d : M.get 1 default = .next 1 .left 2 := rfl

local notation "𝟙" => (1 : Symbol 1)
local notation "𝟘" => (0 : Symbol 1)

/-- Abbreviation: `1^n` prepended to a `ListBlank`. -/
abbrev Bl (n : ℕ) (L : ListBlank (Symbol 1)) : ListBlank (Symbol 1) :=
  List.replicate n (1 : Symbol 1) ++ L

/-- The `(01)^j` comb carried on the left of the counter (adjacent-to-head first). -/
def comb : ℕ → ListBlank (Symbol 1)
  | 0 => ∅
  | j + 1 => ListBlank.cons 0 (ListBlank.cons 1 (comb j))

/-- The counter family `K q j`: state B reading `0`, left `1^(2q+j+1) (01)^j`, right `1^q`. -/
def K (q j : ℕ) : Config 4 1 :=
  ⟨1, Tape.mk' (Bl (2 * q + j + 1) (comb j)) (ListBlank.cons 0 (Bl q ∅))⟩

lemma cons_zero_empty : ListBlank.cons (0 : Symbol 1) ∅ = ∅ :=
  ListBlank.cons_default_empty

/-- One subbounce: `K q (j+1)` reaches `K (q+1) j` (absorb one comb pair). -/
lemma subbounce (q j : ℕ) : K q (j + 1) -[M]->+ K (q + 1) j := by
  have chain :=
    (((((Machine.Multistep.single (step_left_mk' (l₀ := 𝟙) gB0 (Bl (2 * q + j + 1) (comb (j + 1))) (Bl q ∅))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟙) gC1 (Bl (2 * q + j) (comb (j + 1))) (ListBlank.cons 𝟙 (Bl q ∅))))).trans
      (left_run gD1 (2 * q + j) (comb (j + 1)) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl q ∅))))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟘) gD1 (ListBlank.cons 𝟙 (comb j)) (Bl (2 * q + j) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl q ∅))))))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟙) gD0 (comb j) (ListBlank.cons 𝟙 (Bl (2 * q + j) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl q ∅)))))))).trans
      (right_run gB1 (2 * q + j + 3) (comb j) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl q ∅))))
  have hsrc : K q (j + 1) = (⟨1, Tape.mk' (Bl (2 * q + j + 2) (comb (j + 1)))
      (ListBlank.cons 𝟘 (Bl q ∅))⟩ : Config 4 1) := by
    unfold K; rw [show 2 * q + (j + 1) + 1 = 2 * q + j + 2 by omega]
  have htgt : K (q + 1) j = (⟨1, Tape.mk' (Bl (2 * q + j + 3) (comb j))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl q ∅)))⟩ : Config 4 1) := by
    unfold K; rw [show 2 * (q + 1) + j + 1 = 2 * q + j + 3 by omega]; rfl
  rw [hsrc, htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The rightward zig-zag accumulator collapses to the `(01)^n` comb. -/
lemma combeq : ∀ n, zigzagAcc (1 : Symbol 1) 0 n ∅ = comb n
  | 0 => rfl
  | n + 1 => by simp only [zigzagAcc, comb, combeq n]

lemma Bl_zero (L : ListBlank (Symbol 1)) : Bl 0 L = L := rfl

lemma Bl_cons (n : ℕ) (L : ListBlank (Symbol 1)) :
    Bl n (ListBlank.cons 1 L) = Bl (n + 1) L := (replicate_succ_append 1 n L).symm

/-- The reset: `K (m+1) 0` reaches `K 0 (m+2)` (run to the left edge, then rebuild
a fresh comb on the way back right). -/
lemma reset (m : ℕ) : K (m + 1) 0 -[M]->+ K 0 (m + 2) := by
  have chain := ((((((((Machine.Multistep.single
      (step_left_mk' (l₀ := 𝟙) gB0 (Bl (2 * m + 2) (∅ : ListBlank (Symbol 1))) (Bl (m + 1) ∅))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟙) gC1 (Bl (2 * m + 1) (∅ : ListBlank (Symbol 1))) (ListBlank.cons 𝟙 (Bl (m + 1) ∅))))).trans
      (left_run gD1 (2 * m + 1) (∅ : ListBlank (Symbol 1)) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (m + 1) ∅))))).trans
      (Machine.Multistep.single (step_left_edge gD1 (Bl (2 * m + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (m + 1) ∅))))))).trans
      (Machine.Multistep.single (step_left_edge gD0 (ListBlank.cons 𝟙 (Bl (2 * m + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (m + 1) ∅)))))))).trans
      (Machine.Multistep.single (step_left_edge gB0 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (Bl (2 * m + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (m + 1) ∅))))))))).trans
      (Machine.Multistep.single (step_right_mk' gC0 (∅ : ListBlank (Symbol 1)) (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (Bl (2 * m + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (m + 1) ∅)))))))))).trans
      (zigzag_pairs_right gA1 gE1 (m + 2) (ListBlank.cons 𝟘 ∅) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (m + 1) ∅))))).trans
      (Machine.Multistep.single (step_right_mk' gA0 (zigzagAcc 𝟙 0 (m + 2) (ListBlank.cons 𝟘 ∅)) (ListBlank.cons 𝟙 (Bl (m + 1) ∅)))) |>.trans
      (right_run gB1 (m + 2) (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 (m + 2) (ListBlank.cons 𝟘 ∅))) (∅ : ListBlank (Symbol 1)))
  have htgt : (⟨1, Tape.mk' (Bl (m + 2) (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 (m + 2) (ListBlank.cons 𝟘 ∅))))
      (∅ : ListBlank (Symbol 1))⟩ : Config 4 1) = K 0 (m + 2) := by
    unfold K
    simp only [cons_zero_empty, combeq, Bl_cons, Bl_zero, Nat.mul_zero, Nat.zero_add]
  rw [← htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The initial configuration reaches the base case `K 0 1` of the counter family. -/
lemma enters : init -[M]->* K 0 1 := by
  change (⟨0, Tape.mk' ∅ ∅⟩ : Config 4 1) -[M]->* K 0 1
  have htgt : K 0 1 = (⟨1, Tape.mk' (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘
      (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 ∅))))) (∅ : ListBlank (Symbol 1))⟩ : Config 4 1) := by
    unfold K; simp only [comb, cons_zero_empty, Bl_zero]; rfl
  rw [htgt]
  evsteps step_right_blank gA0d _, step_left_blank (l₀ := 𝟙) gB0d _, step_left_edge gC1 _,
    step_left_edge gD0 _, step_left_edge gB0 _, step_right_mk' gC0 _ _,
    step_right_mk' gA1 _ _, step_right_mk' gE1 _ _, step_right_mk' gA0 _ _,
    step_right_mk' gB1 _ _

theorem nonHalting : ¬ M.halts init :=
  ClosedSet.nonHalting (p := fun C => ∃ q j, q + j ≥ 1 ∧ C = K q j) ⟨fun ⟨_, q, j, hqj, hr⟩ => by
    subst hr
    cases j with
    | zero =>
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        exact ⟨⟨K 0 (q' + 2), 0, q' + 2, Nat.succ_pos _, rfl⟩, reset q'⟩
    | succ j => exact ⟨⟨K (q + 1) j, q + 1, j, Nat.le_add_right_of_le (Nat.succ_pos q), rfl⟩, subbounce q j⟩,
    ⟨K 0 1, 0, 1, Nat.le_refl 1, rfl⟩, enters⟩

end SM2

theorem sporadicMachine2_nonHalting : ¬ sporadicMachine2.halts init := SM2.nonHalting

def sporadicMachine3 : Machine 4 1 := mach["1RB1LA_0LC0RE_---1LD_1RA0LC_1RA1RE"]

/-!
### Non-halting proof for `sporadicMachine3`

`1RB1LA_0LC0RE_---1LD_1RA0LC_1RA1RE` is a quadratic counter with the same
two-parameter shape as `SM1`, but anchored on state `A` reading a `0`.  Family
`F a r` = state A reading 0, left `1^a`, right `0 1^(2a+r+2) (01)^r`, closed under
a `subbounce` `F a (r+1) → F (a+1) r` and a `finish` `F a 0 → F 0 (a+1)`.  The
finish zig-zag here is odd-length, so the `zigzag` lemma applies directly.
-/
namespace SM3
open Turing

abbrev M : Machine 4 1 := sporadicMachine3

-- Transition lemmas (A=0, B=1, C=2, D=3, E=4).
lemma gA0 : M.get 0 0 = .next 1 .right 1 := rfl
lemma gA1 : M.get 0 1 = .next 1 .left 0 := rfl
lemma gB1 : M.get 1 1 = .next 0 .right 4 := rfl
lemma gC1 : M.get 2 1 = .next 1 .left 3 := rfl
lemma gD0 : M.get 3 0 = .next 1 .right 0 := rfl
lemma gD1 : M.get 3 1 = .next 0 .left 2 := rfl
lemma gE0 : M.get 4 0 = .next 1 .right 0 := rfl
lemma gE1 : M.get 4 1 = .next 1 .right 4 := rfl
-- Blank-edge transitions (head reading the blank `default`).
lemma gA0d : M.get 0 default = .next 1 .right 1 := rfl
lemma gB0d : M.get 1 default = .next 0 .left 2 := rfl
lemma gE0d : M.get 4 default = .next 1 .right 0 := rfl

local notation "𝟙" => (1 : Symbol 1)
local notation "𝟘" => (0 : Symbol 1)

/-- Abbreviation: `1^n` prepended to a `ListBlank`. -/
abbrev Bl (n : ℕ) (L : ListBlank (Symbol 1)) : ListBlank (Symbol 1) :=
  List.replicate n (1 : Symbol 1) ++ L

/-- The `(01)^r` comb (adjacent-to-head first). -/
def tl : ℕ → ListBlank (Symbol 1)
  | 0 => ∅
  | r + 1 => ListBlank.cons 0 (ListBlank.cons 1 (tl r))

/-- The counter family `F a r`: state A reading 0, left `1^a`, right `0 1^(2a+r+2) (01)^r`. -/
def F (a r : ℕ) : Config 4 1 :=
  ⟨0, Tape.mk' (Bl a ∅) (ListBlank.cons 0 (Bl (2 * a + r + 2) (tl r)))⟩

lemma cons_zero_empty : ListBlank.cons (0 : Symbol 1) ∅ = ∅ :=
  ListBlank.cons_default_empty

/-- The zig-zag accumulator collapses to the `(01)^n` comb. -/
lemma ztl : ∀ n, zigzagAcc (1 : Symbol 1) 0 n ∅ = tl n
  | 0 => rfl
  | n + 1 => by simp only [zigzagAcc, tl, ztl n]

/-- One subbounce: `F a (r+1)` reaches `F (a+1) r`. -/
lemma subbounce (a r : ℕ) : F a (r + 1) -[M]->+ F (a + 1) r := by
  set N := 2 * a + r + 2
  have chain :=
    (((((Machine.Multistep.single (step_right_mk' gA0 (Bl a ∅) (Bl (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r)))))).trans
      (Machine.Multistep.single (step_right_mk' gB1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r))))))).trans
      (right_run gE1 N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r))))).trans
      (Machine.Multistep.single (step_right_mk' gE0 (Bl N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))) (ListBlank.cons 𝟙 (tl r))))).trans
      (left_run gA1 (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (tl r))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟘) gA1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl (N + 1) (tl r))))
  have hsrc : F a (r + 1) = (⟨0, Tape.mk' (Bl a ∅)
      (ListBlank.cons 𝟘 (Bl (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r)))))⟩ : Config 4 1) := by
    unfold F; rw [show 2 * a + (r + 1) + 2 = N + 1 by omega]; rfl
  have htgt : F (a + 1) r = (⟨0, Tape.mk' (ListBlank.cons 𝟙 (Bl a ∅))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (N + 1) (tl r))))⟩ : Config 4 1) := by
    unfold F; rw [show 2 * (a + 1) + r + 2 = N + 2 by omega]; rfl
  rw [hsrc, htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The finish: `F a 0` reaches `F 0 (a+1)`. -/
lemma finish (a : ℕ) : F a 0 -[M]->+ F 0 (a + 1) := by
  have hf := step_left_blank (l₀ := 𝟙) gB0d
      (ListBlank.cons 𝟙 (Bl (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))))
  rw [cons_zero_empty] at hf
  have chain := ((((((((Machine.Multistep.single
      (step_right_mk' gA0 (Bl a ∅) (Bl (2 * a + 2) (∅ : ListBlank (Symbol 1))))).trans
      (Machine.Multistep.single (step_right_mk' gB1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl (2 * a + 1) (∅ : ListBlank (Symbol 1)))))).trans
      (right_run gE1 (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (∅ : ListBlank (Symbol 1)))).trans
      (Machine.Multistep.single (step_right_blank gE0d (Bl (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))))))).trans
      (Machine.Multistep.single (step_right_blank gA0d (ListBlank.cons 𝟙 (Bl (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))))))).trans
      (Machine.Multistep.single hf)).trans
      (zigzag gC1 gD1 (a + 1) 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)) (∅ : ListBlank (Symbol 1)))).trans
      (Machine.Multistep.single (step_right_mk' gD0 (ListBlank.cons 𝟙 (Bl a ∅)) (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 (a + 1) ∅))))).trans
      (left_run gA1 (a + 2) (∅ : ListBlank (Symbol 1)) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 a ∅)))) |>.trans
      (Machine.Multistep.single (step_left_edge gA1 (Bl (a + 2) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 a ∅))))))
  have htgt : (⟨0, Tape.mk' (∅ : ListBlank (Symbol 1))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (a + 2) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 a ∅))))))⟩
      : Config 4 1) = F 0 (a + 1) := by
    unfold F; rw [Nat.mul_zero, Nat.zero_add, ztl a]; rfl
  rw [← htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The initial configuration reaches the base case `F 0 0`. -/
lemma enters : init -[M]->* F 0 0 := by
  change (⟨0, Tape.mk' ∅ ∅⟩ : Config 4 1) -[M]->* F 0 0
  have htgt : F 0 0 = (⟨0, Tape.mk' (∅ : ListBlank (Symbol 1))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 ∅))))⟩ : Config 4 1) := by
    unfold F; simp only [tl, cons_zero_empty]; rfl
  rw [htgt]
  evsteps step_right_blank gA0d _, step_left_blank (l₀ := 𝟙) gB0d _, step_left_edge gC1 _,
    step_right_mk' gD0 _ _, step_left_mk' (l₀ := 𝟙) gA1 _ _, step_left_edge gA1 _

theorem nonHalting : ¬ M.halts init :=
  ClosedSet.nonHalting (p := fun C => ∃ a r, C = F a r) ⟨fun ⟨_, a, r, hr⟩ => by
    subst hr
    cases r with
    | zero => exact ⟨⟨F 0 (a + 1), 0, a + 1, rfl⟩, finish a⟩
    | succ r => exact ⟨⟨F (a + 1) r, a + 1, r, rfl⟩, subbounce a r⟩,
    ⟨F 0 0, 0, 0, rfl⟩, enters⟩

end SM3

theorem sporadicMachine3_nonHalting : ¬ sporadicMachine3.halts init := SM3.nonHalting

def sporadicMachine4 : Machine 4 1 := mach["1RB1LA_0LC0RE_---1LD_1LA0LC_1RA1RE"]

/-!
### Non-halting proof for `sporadicMachine4`

Identical to `SM3` except `D` reading `0` moves *left* (`1LA`) instead of right.
Same family `F a r` = state A reading 0, left `1^a`, right `0 1^(2a+r+2) (01)^r`; the
`subbounce` is literally the same, and the `finish` differs only in the post-zig-zag
turn (one left step instead of a right step + longer sweep).
-/
namespace SM4
open Turing

abbrev M : Machine 4 1 := sporadicMachine4

lemma gA0 : M.get 0 0 = .next 1 .right 1 := rfl
lemma gA1 : M.get 0 1 = .next 1 .left 0 := rfl
lemma gB1 : M.get 1 1 = .next 0 .right 4 := rfl
lemma gC1 : M.get 2 1 = .next 1 .left 3 := rfl
lemma gD0 : M.get 3 0 = .next 1 .left 0 := rfl
lemma gD1 : M.get 3 1 = .next 0 .left 2 := rfl
lemma gE0 : M.get 4 0 = .next 1 .right 0 := rfl
lemma gE1 : M.get 4 1 = .next 1 .right 4 := rfl
lemma gA0d : M.get 0 default = .next 1 .right 1 := rfl
lemma gB0d : M.get 1 default = .next 0 .left 2 := rfl
lemma gE0d : M.get 4 default = .next 1 .right 0 := rfl

local notation "𝟙" => (1 : Symbol 1)
local notation "𝟘" => (0 : Symbol 1)

abbrev Bl (n : ℕ) (L : ListBlank (Symbol 1)) : ListBlank (Symbol 1) :=
  List.replicate n (1 : Symbol 1) ++ L

def tl : ℕ → ListBlank (Symbol 1)
  | 0 => ∅
  | r + 1 => ListBlank.cons 0 (ListBlank.cons 1 (tl r))

def F (a r : ℕ) : Config 4 1 :=
  ⟨0, Tape.mk' (Bl a ∅) (ListBlank.cons 0 (Bl (2 * a + r + 2) (tl r)))⟩

lemma cons_zero_empty : ListBlank.cons (0 : Symbol 1) ∅ = ∅ :=
  ListBlank.cons_default_empty

lemma ztl : ∀ n, zigzagAcc (1 : Symbol 1) 0 n ∅ = tl n
  | 0 => rfl
  | n + 1 => by simp only [zigzagAcc, tl, ztl n]

lemma Bl_cons (n : ℕ) (L : ListBlank (Symbol 1)) :
    Bl n (ListBlank.cons 1 L) = Bl (n + 1) L := (replicate_succ_append 1 n L).symm

/-- One subbounce: `F a (r+1)` reaches `F (a+1) r` (same as SM3). -/
lemma subbounce (a r : ℕ) : F a (r + 1) -[M]->+ F (a + 1) r := by
  set N := 2 * a + r + 2
  have chain :=
    (((((Machine.Multistep.single (step_right_mk' gA0 (Bl a ∅) (Bl (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r)))))).trans
      (Machine.Multistep.single (step_right_mk' gB1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r))))))).trans
      (right_run gE1 N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r))))).trans
      (Machine.Multistep.single (step_right_mk' gE0 (Bl N (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))) (ListBlank.cons 𝟙 (tl r))))).trans
      (left_run gA1 (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (tl r))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟘) gA1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl (N + 1) (tl r))))
  have hsrc : F a (r + 1) = (⟨0, Tape.mk' (Bl a ∅)
      (ListBlank.cons 𝟘 (Bl (N + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (tl r)))))⟩ : Config 4 1) := by
    unfold F; rw [show 2 * a + (r + 1) + 2 = N + 1 by omega]; rfl
  have htgt : F (a + 1) r = (⟨0, Tape.mk' (ListBlank.cons 𝟙 (Bl a ∅))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl (N + 1) (tl r))))⟩ : Config 4 1) := by
    unfold F; rw [show 2 * (a + 1) + r + 2 = N + 2 by omega]; rfl
  rw [hsrc, htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The finish: `F a 0` reaches `F 0 (a+1)`. -/
lemma finish (a : ℕ) : F a 0 -[M]->+ F 0 (a + 1) := by
  have hf := step_left_blank (l₀ := 𝟙) gB0d
      (ListBlank.cons 𝟙 (Bl (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))))
  rw [cons_zero_empty] at hf
  have chain := ((((((((Machine.Multistep.single
      (step_right_mk' gA0 (Bl a ∅) (Bl (2 * a + 2) (∅ : ListBlank (Symbol 1))))).trans
      (Machine.Multistep.single (step_right_mk' gB1 (ListBlank.cons 𝟙 (Bl a ∅)) (Bl (2 * a + 1) (∅ : ListBlank (Symbol 1)))))).trans
      (right_run gE1 (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))) (∅ : ListBlank (Symbol 1)))).trans
      (Machine.Multistep.single (step_right_blank gE0d (Bl (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅))))))).trans
      (Machine.Multistep.single (step_right_blank gA0d (ListBlank.cons 𝟙 (Bl (2 * a + 1) (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)))))))).trans
      (Machine.Multistep.single hf)).trans
      (zigzag gC1 gD1 (a + 1) 𝟘 (ListBlank.cons 𝟙 (Bl a ∅)) (∅ : ListBlank (Symbol 1)))).trans
      (Machine.Multistep.single (step_left_mk' (l₀ := 𝟙) gD0 (Bl a ∅) (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 (a + 1) ∅))))).trans
      (left_run gA1 a (∅ : ListBlank (Symbol 1)) (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 (a + 1) ∅)))) |>.trans
      (Machine.Multistep.single (step_left_edge gA1 (Bl a (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 (a + 1) ∅))))))
  have htgt : (⟨0, Tape.mk' (∅ : ListBlank (Symbol 1))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (Bl a (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (zigzagAcc 𝟙 0 (a + 1) ∅))))))⟩
      : Config 4 1) = F 0 (a + 1) := by
    unfold F; rw [Nat.mul_zero, Nat.zero_add, ztl (a + 1), Bl_cons, Bl_cons]; rfl
  rw [← htgt]
  exact Machine.Progress.from_multistep' (Nat.succ_pos _) chain

/-- The initial configuration reaches `F 0 0`. -/
lemma enters : init -[M]->* F 0 0 := by
  change (⟨0, Tape.mk' ∅ ∅⟩ : Config 4 1) -[M]->* F 0 0
  have htgt : F 0 0 = (⟨0, Tape.mk' (∅ : ListBlank (Symbol 1))
      (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 ∅))))⟩ : Config 4 1) := by
    unfold F; simp only [tl, cons_zero_empty]; rfl
  rw [htgt]
  evsteps step_right_blank gA0d _, step_left_blank (l₀ := 𝟙) gB0d _,
    step_left_edge gC1 _, step_left_edge gD0 _

theorem nonHalting : ¬ M.halts init :=
  ClosedSet.nonHalting (p := fun C => ∃ a r, C = F a r) ⟨fun ⟨_, a, r, hr⟩ => by
    subst hr
    cases r with
    | zero => exact ⟨⟨F 0 (a + 1), 0, a + 1, rfl⟩, finish a⟩
    | succ r => exact ⟨⟨F (a + 1) r, a + 1, r, rfl⟩, subbounce a r⟩,
    ⟨F 0 0, 0, 0, rfl⟩, enters⟩

end SM4

theorem sporadicMachine4_nonHalting : ¬ sporadicMachine4.halts init := SM4.nonHalting

def sporadicMachine5 : Machine 4 1 := mach["1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC"]
theorem sporadicMachine5_nonHalting
    (backend : Deciders.Skelet.Skelet1.ProofBackend) :
    ¬ sporadicMachine5.halts init := by
  simpa only [sporadicMachine5, init] using backend.nonhalt

def sporadicMachine6 : Machine 4 1 := Deciders.Skelet.Skelet10.M
theorem sporadicMachine6_nonHalting : ¬ sporadicMachine6.halts init :=
  Deciders.Skelet.Skelet10.nonHalting

def sporadicMachine7 : Machine 4 1 := Deciders.Skelet.Skelet15.M
theorem sporadicMachine7_nonHalting : ¬ sporadicMachine7.halts init :=
  Deciders.Skelet.Skelet15.nonHalting

def sporadicMachine8 : Machine 4 1 := mach["1RB---_0LC1RE_0LD1LC_1RA1LB_0RB0RA"]
/-- Skelet #17 does not halt: the Gray-code counter proof, ported from Coq
`BB5_Skelet17.v` (see `Busybeaver/Deciders/Skelet/Skelet17.lean`). -/
theorem sporadicMachine8_nonHalting : ¬ sporadicMachine8.halts init :=
  Deciders.Skelet.Skelet17.nonHalting

def sporadicMachine9 : Machine 4 1 := mach["1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LC---"]
theorem sporadicMachine9_nonHalting : ¬ sporadicMachine9.halts init :=
  Deciders.Skelet.Skelet26.nonHalting

def sporadicMachine10 : Machine 4 1 := mach["1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RE"]
theorem sporadicMachine10_nonHalting : ¬ sporadicMachine10.halts init :=
  Deciders.Skelet.Skelet33.nonHalting

def sporadicMachine11 : Machine 4 1 := mach["1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RA"]
theorem sporadicMachine11_nonHalting : ¬ sporadicMachine11.halts init :=
  Deciders.Skelet.Skelet34.nonHalting

def sporadicMachine12 : Machine 4 1 := mach["1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0LA"]
theorem sporadicMachine12_nonHalting : ¬ sporadicMachine12.halts init :=
  Deciders.Skelet.Skelet35.nonHalting

/-- A sporadic holdout machine bundled with a proof that it never halts. -/
structure SporadicCert where
  machine : Machine 4 1
  nonHalting : ¬ machine.halts init

/-- Backend-independent identifiers for the sporadic registry.  Table keys and
proof-carrying certificates are both derived from this one ordered list. -/
inductive SporadicId where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12
deriving DecidableEq, Repr

def SporadicId.all : List SporadicId :=
  [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9, .s10, .s11, .s12]

def SporadicId.machine : SporadicId → Machine 4 1
  | .s0 => sporadicMachine0
  | .s1 => sporadicMachine1
  | .s2 => sporadicMachine2
  | .s3 => sporadicMachine3
  | .s4 => sporadicMachine4
  | .s5 => sporadicMachine5
  | .s6 => sporadicMachine6
  | .s7 => sporadicMachine7
  | .s8 => sporadicMachine8
  | .s9 => sporadicMachine9
  | .s10 => sporadicMachine10
  | .s11 => sporadicMachine11
  | .s12 => sporadicMachine12

theorem SporadicId.nonHalting
    (backend : Deciders.Skelet.Skelet1.ProofBackend) :
    (id : SporadicId) → ¬ id.machine.halts init
  | .s0 => sporadicMachine0_nonHalting
  | .s1 => sporadicMachine1_nonHalting
  | .s2 => sporadicMachine2_nonHalting
  | .s3 => sporadicMachine3_nonHalting
  | .s4 => sporadicMachine4_nonHalting
  | .s5 => sporadicMachine5_nonHalting backend
  | .s6 => sporadicMachine6_nonHalting
  | .s7 => sporadicMachine7_nonHalting
  | .s8 => sporadicMachine8_nonHalting
  | .s9 => sporadicMachine9_nonHalting
  | .s10 => sporadicMachine10_nonHalting
  | .s11 => sporadicMachine11_nonHalting
  | .s12 => sporadicMachine12_nonHalting

def SporadicId.cert
    (backend : Deciders.Skelet.Skelet1.ProofBackend)
    (id : SporadicId) : SporadicCert :=
  ⟨id.machine, id.nonHalting backend⟩

/-- The certified sporadic holdouts for a selected Skelet #1 backend. -/
def sporadicCerts
    (backend : Deciders.Skelet.Skelet1.ProofBackend) : List SporadicCert :=
  SporadicId.all.map (SporadicId.cert backend)

/-- Sound dispatch for the `.sporadic` table entry.  We are handed an arbitrary
`M`, so we recover its identity by matching it against the certified holdouts and
return that machine's non-halting proof; if `M` is none of them we stay
`.unknown` rather than fabricate a certificate.  In practice the table lookup
only routes the 13 holdouts here, but the match keeps the proof honest. -/
def sporadicResult : List SporadicCert → (M : Machine 4 1) → HaltM M Unit
  | [], _ => .unknown ()
  | c :: rest, M =>
      if h : c.machine = M then .loops_prf (h ▸ c.nonHalting)
      else sporadicResult rest M

def haltDecider (bound : ℕ) (M : Machine l s) : HaltM M Unit := do
  let _ ← TM.Table.boundedExplore bound M
  .unknown ()

def EntryDecider.run
    (backend : Deciders.Skelet.Skelet1.ProofBackend)
    (d : EntryDecider) (M : Machine 4 1) : HaltM M Unit :=
  match d with
  | .nGram 0 len bound =>
      nGramCPSDecider { n := len, bound } M
  | .nGram history len bound =>
      nGramCPSHistoryDecider { history, left := len, right := len, bound } M
  | .nGramLRU len bound =>
      nGramCPSLRUDecider { left := len, right := len, bound } M
  | .repWL len threshold maxT bound =>
      Deciders.RepWL.decider { len, threshold, maxT, bound } M
  | .halt bound =>
      haltDecider bound M
  | .loop1 bound =>
      Deciders.Loop1.decider bound M
  | .far states dfa =>
      Deciders.FAR.decider 5000001 { states, dfa := dfa.toArray } M
  | .wfar maxD leftStates left rightStates right bound =>
      Deciders.WFAR.decider {
        maxD
        left := { states := leftStates, trans := left.toArray }
        right := { states := rightStates, trans := right.toArray }
        bound
      } M
  | .sporadic =>
      sporadicResult (sporadicCerts backend) M
  | .unsupported _ =>
      .unknown ()

def machineCode (M : Machine 4 1) : String :=
  toString (repr M)

def findEntry? (entries : List Entry) (M : Machine 4 1) : Option EntryDecider :=
  let code := machineCode M
  entries.findSome? fun entry =>
    if entry.fst = code then
      some entry.snd
    else
      none

def tableOfEntries (entries : List Entry) : Table :=
  Std.HashMap.ofList entries

def findInTable? (table : Table) (M : Machine 4 1) : Option EntryDecider :=
  table.get? (machineCode M)

def decider
    (backend : Deciders.Skelet.Skelet1.ProofBackend)
    (entries : List Entry) (M : Machine 4 1) : HaltM M Unit :=
  match findEntry? entries M with
  | none => .unknown ()
  | some d => d.run backend M

def tableDecider
    (backend : Deciders.Skelet.Skelet1.ProofBackend)
    (table : Table) (M : Machine 4 1) : HaltM M Unit :=
  match findInTable? table M with
  | none => .unknown ()
  | some d => d.run backend M

def emptyEntries : List Entry := []

def sporadicEntries : List Entry :=
  SporadicId.all.map fun id => (machineCode id.machine, .sporadic)

def initialEntries : List Entry :=
  sporadicEntries

def initialTable : Table :=
  tableOfEntries initialEntries

/-!
## Normal-form (NF) table lookup

Coq's BB5 pipeline ends with `NF_decider table_based_decider`, which canonicalises
each machine with `TM_to_NF` before the table lookup.  This catches machines the
enumeration emits in a different orbit representative than the hardcoded key (mirror
images, or machines whose leading transition writes a blank).  We port `TM_to_NF`
(`List_Tape.v`) as an executable transform built from the existing `perm` (state
swap) and `symm` (tape reversal) symmetries.

The transform preserves non-halting, so a non-halting verdict for `toNF M`
transfers to `M`; `toNF_equiv` and `toNF_nonHalting` below establish that
transfer.
-/

/-- `St_suc`, saturating at the top state, matching Coq's `St_suc` (`St4 ↦ St4`). -/
def stSuc (cur : Label l) : Label l :=
  if h : cur.val + 1 ≤ l then ⟨cur.val + 1, by omega⟩ else cur

/-- `TM_to_write_nonzero_first`: relabel so the first transition writes a non-blank
symbol, by repeatedly swapping the start state with the target of a blank-writing
first move. -/
def writeNonzeroFirst : ℕ → Machine l s → Machine l s
  | 0, M => M
  | T + 1, M =>
    match M.get default default with
    | .next sym _ tgt =>
        if sym = default ∧ tgt ≠ default then
          writeNonzeroFirst T (M.perm default tgt)
        else M
    | .halt => M

/-- `TM_to_TNF_NF`: simulate from the blank tape and rename states into first-visit
order via state swaps. -/
def tnfRelabel : ℕ → Machine l s → Label l → Config l s → Machine l s
  | 0, M, _, _ => M
  | T + 1, M, cur, C =>
    match M.step C with
    | none => M
    | some C0 =>
        if cur.val < C0.state.val then
          let nxt := stSuc cur
          if nxt = C0.state then
            tnfRelabel T M nxt C0
          else
            tnfRelabel T (M.perm nxt C0.state) nxt ⟨nxt, C0.tape⟩
        else
          tnfRelabel T M cur C0

/-- `TM_to_rev_NF`: mirror the machine if its first move is to the left. -/
def revNF (M : Machine l s) : Machine l s :=
  match M.get default default with
  | .next _ .left _ => M.symm
  | _ => M

/-- Coq's `TM_to_NF`: write-nonzero-first, then TNF relabel (110 steps), then
reverse-if-left.  `TM_simplify` is the identity here and is omitted. -/
def toNF (M : Machine l s) : Machine l s :=
  revNF (tnfRelabel 110 (writeNonzeroFirst 100 M) default init)

/-- Consing the blank symbol onto the blank tape yields the blank tape. -/
lemma ListBlank_cons_default {Γ : Type} [Inhabited Γ] :
    Turing.ListBlank.cons (default : Γ) default = default :=
  Turing.ListBlank.cons_default_empty

/-- Writing the blank symbol on the blank tape and moving keeps the blank tape. -/
lemma write_default_move_default {Γ : Type} [Inhabited Γ] (d : Turing.Dir) :
    ((default : Turing.Tape Γ).write default).move d = default := by
  have hl : (default : Turing.Tape Γ).left = default := rfl
  have hr : (default : Turing.Tape Γ).right = default := rfl
  have hh : (default : Turing.ListBlank Γ).head = default := rfl
  have ht : (default : Turing.ListBlank Γ).tail = default := rfl
  cases d <;>
    simp only [Turing.Tape.write, Turing.Tape.move, hl, hr, hh, ht, ListBlank_cons_default] <;>
    rfl

/-
Swapping the start state with the target of a *blank-writing* first move
preserves halting from `init`.
-/
lemma writeNonzeroFirst_swap_equiv {M : Machine l s} {d : Turing.Dir} {tgt : Label l}
    (h : M.get default default = .next default d tgt) :
    ((M, init) : Machine l s × Config l s) =H (M.perm default tgt, init) := by
  refine Machine.equi_halts.trans (B := ⟨M, ⟨tgt, default⟩⟩)
    (Machine.equi_halts.mono (Machine.Multistep.single
      (Machine.step.some' h rfl (write_default_move_default d).symm))) ?_
  have hpe := Machine.perm.equiv (M := M) (q := default) (q' := tgt) (C := tgt) (T := default)
  simp only [Machine.swap.right] at hpe
  exact hpe

/-- `writeNonzeroFirst` preserves halting from `init`. -/
lemma writeNonzeroFirst_equiv : ∀ (T : ℕ) (M : Machine l s),
    ((M, init) : Machine l s × Config l s) =H (writeNonzeroFirst T M, init)
  | 0, _ => Machine.equi_halts.refl
  | T + 1, M => by
      simp only [writeNonzeroFirst]
      cases h : M.get default default with
      | halt => exact Machine.equi_halts.refl
      | next sym dir tgt =>
          dsimp only
          split_ifs with hcond
          · rw [hcond.1] at h
            exact (writeNonzeroFirst_swap_equiv h).trans (writeNonzeroFirst_equiv T _)
          · exact Machine.equi_halts.refl

/-- `tnfRelabel` preserves halting from `init` (each renaming step is a state
swap of two non-start states, hence an `nz_equi`). -/
lemma tnfRelabel_equiv : ∀ (T : ℕ) (M : Machine l s) (cur : Label l) (C : Config l s),
    ((M, init) : Machine l s × Config l s) =H (tnfRelabel T M cur C, init)
  | 0, _, _, _ => Machine.equi_halts.refl
  | T + 1, M, cur, C => by
      simp only [tnfRelabel]
      cases h : M.step C with
      | none => exact Machine.equi_halts.refl
      | some C0 =>
          dsimp only
          split_ifs with hlt heq
          · exact tnfRelabel_equiv T M _ C0
          · have hnxt_ne : stSuc cur ≠ default := by
              unfold stSuc
              split_ifs with hle
              · exact Fin.ne_of_val_ne (Nat.succ_ne_zero _)
              · exact Fin.ne_of_val_ne (by omega)
            have hC0_ne : C0.state ≠ default :=
              Fin.ne_of_val_ne (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt))
            exact (Machine.perm.nz_equi hnxt_ne hC0_ne).trans (tnfRelabel_equiv T _ _ _)
          · exact tnfRelabel_equiv T M cur C0

/-- `revNF` preserves halting from `init` (identity or a tape reversal). -/
lemma revNF_equiv (M : Machine l s) :
    ((M, init) : Machine l s × Config l s) =H (revNF M, init) := by
  unfold revNF
  cases M.get default default with
  | halt => exact Machine.equi_halts.refl
  | next _ dir _ =>
      cases dir
      · exact Machine.symm.equiv
      · exact Machine.equi_halts.refl

/-- `toNF` preserves halting from `init`. -/
lemma toNF_equiv (M : Machine l s) :
    ((M, init) : Machine l s × Config l s) =H (toNF M, init) :=
  ((writeNonzeroFirst_equiv 100 M).trans
    (tnfRelabel_equiv 110 (writeNonzeroFirst 100 M) default init)).trans (revNF_equiv _)

/-- `toNF` preserves non-halting. -/
theorem toNF_nonHalting {M : Machine l s} (h : ¬ (toNF M).halts init) : ¬ M.halts init :=
  fun hc => h ((toNF_equiv M).mp hc)

/-- Normal-form table decider: canonicalise with `toNF`, look the result up in the
table, and transfer a non-halting verdict back to the original machine.  Mirrors
Coq's `NF_decider table_based_decider` (only the non-halting direction propagates).

A `.halt` row is skipped before running its decider: `toNF` preserves halting in both
directions, so a normalised machine matching a halt row necessarily halts, and the
only verdict its `haltDecider` could produce is a `.halts_prf` we discard here.
Running it would spend tens of millions of steps in a halting search for nothing. -/
def nfTableDecider
    (backend : Deciders.Skelet.Skelet1.ProofBackend)
    (table : Table) (M : Machine 4 1) : HaltM M Unit :=
  match findInTable? table (toNF M) with
  | some (.halt _) => .unknown ()
  | some d =>
      match d.run backend (toNF M) with
      | .loops_prf hnh => .loops_prf (toNF_nonHalting hnh)
      | _ => .unknown ()
  | none => .unknown ()

end Deciders.BB5Table
