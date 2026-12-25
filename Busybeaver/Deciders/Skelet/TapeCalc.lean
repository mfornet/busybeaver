import Busybeaver.Deciders.Sweep

/-!
# Directed-tape calculus (head on the left)

The reusable "head reads the top of the left side" configuration `headL`
(Coq BusyCoq's `l <{{q}} r`) and the corresponding abstract-left leftward step,
generic over `Machine l s`.  This is the same calculus proven inline for SM6
(Skelet #10) in `BB5Table.lean`, hoisted here so the binary-counter holdouts
SM9–12 can share it.

Also provides `RawCfg`, a quotient-free concrete tape simulator with binary
step decomposition (`RawCfg.run`), allowing kernel-checked verification of
hundreds of concrete steps in milliseconds without `maxRecDepth` overrides.
-/

namespace TM.Table

open Turing

variable {l s : ℕ} {M : Machine l s}

/-- Head-on-left directed configuration (Coq `l <{{q}} r`): the head reads the
top of `L`, so the underlying tape is `mk' L.tail (L.head :: R)`. -/
def headL (q : Label l) (L R : ListBlank (Symbol s)) : Config l s :=
  ⟨q, Tape.mk' L.tail (ListBlank.cons L.head R)⟩

@[simp] lemma headL_cons (q : Label l) (a : Symbol s) (L R : ListBlank (Symbol s)) :
    headL q (ListBlank.cons a L) R = ⟨q, Tape.mk' L (ListBlank.cons a R)⟩ := by
  simp [headL]

lemma headL_empty (q : Label l) (R : ListBlank (Symbol s)) :
    headL q ∅ R = ⟨q, Tape.mk' ∅ (ListBlank.cons default R)⟩ := rfl

/-- A leftward step with the left side abstract, landing in `headL` form
(the general form of `step_left_mk'`). -/
lemma step_left_head {q q' : Label l} {a b : Symbol s}
    (h : M.get q a = .next b .left q') (L R : ListBlank (Symbol s)) :
    (⟨q, Tape.mk' L (ListBlank.cons a R)⟩ : Config l s) -[M]-> headL q' L (ListBlank.cons b R) := by
  refine Machine.step.some' h ?_ ?_
  · simp
  · simp [Tape.write_mk', Tape.move_left_mk']

/-! ## Quotient-free concrete stepper -/

/-- Strip trailing blank symbols from a raw tape side. -/
def trimBlanks {s : ℕ} : List (Symbol s) → List (Symbol s)
  | [] => []
  | a :: l =>
      match trimBlanks l with
      | [] => if a = default then [] else [a]
      | l' => a :: l'

lemma mk_trimBlanks {s : ℕ} (l : List (Symbol s)) :
    ListBlank.mk (trimBlanks l) = ListBlank.mk l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [trimBlanks]
      cases h : trimBlanks l with
      | nil =>
          rw [h] at ih
          simp only
          split_ifs with ha
          · subst ha
            change ∅ = ListBlank.cons default (ListBlank.mk l)
            rw [← ih]; exact ListBlank.cons_default_empty.symm
          · change ListBlank.cons a ∅ = ListBlank.cons a (ListBlank.mk l)
            rw [← ih]; rfl
      | cons b bs =>
          rw [h] at ih
          change ListBlank.cons a (ListBlank.mk (b :: bs)) = ListBlank.cons a (ListBlank.mk l)
          rw [ih]

/-- Quotient-free tape configuration for fast kernel-checked concrete stepping. -/
structure RawCfg (l s : ℕ) where
  state : Label l
  head : Symbol s
  left : List (Symbol s)
  right : List (Symbol s)
  deriving DecidableEq

/-- Initial blank configuration as a `RawCfg`. -/
def RawCfg.init {l s : ℕ} : RawCfg l s := ⟨default, default, [], []⟩

/-- Embed a `RawCfg` into `TM.Table.Config`. -/
def RawCfg.toConfig {l s : ℕ} (c : RawCfg l s) : Config l s :=
  ⟨c.state, ⟨c.head, ListBlank.mk c.left, ListBlank.mk c.right⟩⟩

lemma RawCfg.toConfig_init {l s : ℕ} : (RawCfg.init : RawCfg l s).toConfig = TM.Table.init := rfl

/-- Normalize trailing blanks on both sides of a `RawCfg`. -/
def RawCfg.trim {l s : ℕ} (c : RawCfg l s) : RawCfg l s :=
  ⟨c.state, c.head, trimBlanks c.left, trimBlanks c.right⟩

lemma RawCfg.toConfig_trim {l s : ℕ} (c : RawCfg l s) : c.trim.toConfig = c.toConfig := by
  simp only [RawCfg.trim, RawCfg.toConfig, mk_trimBlanks]

/-- Single concrete step on `RawCfg` using a transition function `δ`. -/
def RawCfg.step {l s : ℕ} (δ : Label l → Symbol s → Stmt l s) (c : RawCfg l s) :
    Option (RawCfg l s) :=
  match δ c.state c.head with
  | .halt => none
  | .next sym .left q' =>
      match c.left with
      | [] => some ⟨q', default, [], sym :: c.right⟩
      | h :: l' => some ⟨q', h, l', sym :: c.right⟩
  | .next sym .right q' =>
      match c.right with
      | [] => some ⟨q', default, sym :: c.left, []⟩
      | h :: r' => some ⟨q', h, sym :: c.left, r'⟩

lemma RawCfg.step_sound {l s : ℕ} {M : Machine l s} {δ : Label l → Symbol s → Stmt l s}
    (hδ : ∀ q a, δ q a = M.get q a) {c c' : RawCfg l s} (h : c.step δ = some c') :
    c.toConfig -[M]-> c'.toConfig := by
  rcases c with ⟨q, hd, L, R⟩
  simp only [RawCfg.step] at h
  cases hget : δ q hd with
  | halt => rw [hget] at h; cases h
  | next sym dir q' =>
      rw [hget] at h
      have hM : M.get q hd = .next sym dir q' := (hδ q hd).symm.trans hget
      cases dir with
      | left =>
          cases L <;> cases h <;>
            refine Machine.step.some' hM rfl ?_ <;>
            simp [Tape.write, Tape.move, ListBlank.cons_mk]
      | right =>
          cases R <;> cases h <;>
            refine Machine.step.some' hM rfl ?_ <;>
            simp [Tape.write, Tape.move, ListBlank.cons_mk]

/-- Run `n` steps using binary decomposition with fuel `k` (`O(log n)` recursion depth). -/
def RawCfg.runBits {l s : ℕ} (δ : Label l → Symbol s → Stmt l s) :
    ℕ → ℕ → RawCfg l s → Option (RawCfg l s)
  | 0, _, c => some c
  | k + 1, n, c =>
      if n = 0 then some c
      else
        let c1 := if n % 2 = 1 then c.step δ else some c
        (c1.bind (RawCfg.runBits δ k (n / 2))).bind (RawCfg.runBits δ k (n / 2))

/-- Run up to `2^20 - 1` steps with `O(log n)` recursion depth (no `maxRecDepth` needed). -/
def RawCfg.run {l s : ℕ} (δ : Label l → Symbol s → Stmt l s) (n : ℕ) (c : RawCfg l s) :
    Option (RawCfg l s) :=
  c.runBits δ 20 n

lemma RawCfg.runBits_sound {l s : ℕ} {M : Machine l s} {δ : Label l → Symbol s → Stmt l s}
    (hδ : ∀ q a, δ q a = M.get q a) :
    ∀ (k n : ℕ) {c d : RawCfg l s}, c.runBits δ k n = some d → c.toConfig -[M]->* d.toConfig
  | 0, _, _, _, h => by cases h; exact Machine.EvStep.refl
  | k + 1, n, c, d, h => by
      simp only [RawCfg.runBits] at h
      split_ifs at h with h0 hmod
      · cases h; exact Machine.EvStep.refl
      · rcases Option.bind_eq_some_iff.mp h with ⟨m2, hm2, hd⟩
        rcases Option.bind_eq_some_iff.mp hm2 with ⟨m1, hm1, hm12⟩
        exact (Machine.EvStep.step (RawCfg.step_sound hδ hm1)
          (runBits_sound hδ k (n / 2) hm12)).trans (runBits_sound hδ k (n / 2) hd)
      · rcases Option.bind_eq_some_iff.mp h with ⟨m2, hm2, hd⟩
        rcases Option.bind_eq_some_iff.mp hm2 with ⟨m1, hm1, hm12⟩
        cases hm1
        exact (runBits_sound hδ k (n / 2) hm12).trans (runBits_sound hδ k (n / 2) hd)

/-- Kernel-checked multi-step reachability via `RawCfg.run` with trailing-blank trimming. -/
lemma RawCfg.run_evstep_fn {l s : ℕ} {M : Machine l s} {δ : Label l → Symbol s → Stmt l s}
    (hδ : ∀ q a, δ q a = M.get q a) (n : ℕ) {c d : RawCfg l s} {C D : Config l s}
    (hC : c.toConfig = C) (hD : d.toConfig = D)
    (h : (c.run δ n).map RawCfg.trim = some d) :
    C -[M]->* D := by
  rw [← hC, ← hD]
  rcases Option.map_eq_some_iff.mp h with ⟨m, hm, rfl⟩
  rw [m.toConfig_trim]
  exact runBits_sound hδ 20 n hm

lemma RawCfg.run_evstep {l s : ℕ} {M : Machine l s} (n : ℕ) {c d : RawCfg l s}
    {C D : Config l s} (hC : c.toConfig = C) (hD : d.toConfig = D)
    (h : (c.run M.get n).map RawCfg.trim = some d) :
    C -[M]->* D :=
  RawCfg.run_evstep_fn (fun _ _ => rfl) n hC hD h

end TM.Table
