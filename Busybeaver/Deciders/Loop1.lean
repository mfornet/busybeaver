import Busybeaver.TM.Table
import Busybeaver.TM.Table.Reachability

open TM.Table

namespace Deciders.Loop1

structure HistoryEntry (l s : ℕ) where
  cfg : Config l s
  pos : Int
deriving DecidableEq

def dirDelta : Turing.Dir → Int
  | .left => -1
  | .right => 1

def sameStateHead (a b : HistoryEntry l s) : Bool :=
  decide (a.cfg.state = b.cfg.state) && decide (a.cfg.tape.head = b.cfg.tape.head)

def noVisitedRight (h : HistoryEntry l s) : Bool :=
  decide (h.cfg.tape.right = (default : Turing.ListBlank (Symbol s)))

def noVisitedLeft (h : HistoryEntry l s) : Bool :=
  decide (h.cfg.tape.left = (default : Turing.ListBlank (Symbol s)))

def baseLoopCheck (h0 h1 : HistoryEntry l s) (n : ℕ) (dpos : Int) : Bool :=
  n == 0 && (
    if dpos = 0 then
      decide (h1.pos = h0.pos)
    else if dpos > 0 then
      noVisitedRight h1 && decide (h1.pos < h0.pos)
    else
      noVisitedLeft h1 && decide (h0.pos < h1.pos)
  )

def verifyLoop1 (h0 h1 : HistoryEntry l s) :
    List (HistoryEntry l s) → List (HistoryEntry l s) → ℕ → Int → Bool
  | h0' :: ls0', h1' :: ls1', n, dpos =>
      sameStateHead h0 h1 && (
        baseLoopCheck h0 h1 n dpos ||
        verifyLoop1 h0' h1' ls0' ls1' n.pred dpos
      )
  | _, _, n, dpos =>
      sameStateHead h0 h1 && baseLoopCheck h0 h1 n dpos

def findLoop1 (h0 h1 h2 : HistoryEntry l s) (ls0 : List (HistoryEntry l s)) :
    List (HistoryEntry l s) → List (HistoryEntry l s) → ℕ → Bool
  | h1' :: ls1', _ :: h2' :: ls2', n =>
      (
        sameStateHead h0 h1 &&
        sameStateHead h0 h2 &&
        verifyLoop1 h0 h1 ls0 (h1' :: ls1') (n + 1) (h0.pos - h1.pos)
      ) ||
      findLoop1 h0 h1' h2' ls0 ls1' ls2' (n + 1)
  | _, _, n =>
      sameStateHead h0 h1 &&
      sameStateHead h0 h2 &&
      verifyLoop1 h0 h1 ls0 [] (n + 1) (h0.pos - h1.pos)
termination_by ls1 _ _ => ls1.length

def findLoop10 (h0 h1 : HistoryEntry l s) : List (HistoryEntry l s) → Bool
  | h2 :: ls' => findLoop1 h0 h1 h2 (h1 :: h2 :: ls') (h2 :: ls') ls' 0
  | [] => false

def step? (M : Machine l s) (h : HistoryEntry l s) : Option (HistoryEntry l s) :=
  match M.get h.cfg.state h.cfg.tape.head with
  | .halt => none
  | .next sym dir state =>
      some {
        cfg := { state, tape := h.cfg.tape.write sym |>.move dir }
        pos := h.pos + dirDelta dir
      }

def runFrom (M : Machine l s) : ℕ → HistoryEntry l s → List (HistoryEntry l s) → Bool
  | 0, _, _ => false
  | fuel + 1, cur, history =>
      match step? M cur with
      | none => false
      | some next =>
          match fuel with
          | 0 => findLoop10 next cur history
          | _ + 1 => runFrom M fuel next (cur :: history)

def run (bound : ℕ) (M : Machine l s) : Bool :=
  runFrom M bound { cfg := init, pos := 0 } []

namespace Correctness

variable {l s : ℕ}

/-- Absolute symbol at integer position `x`, independent of the head location.
The history entry carries the absolute head position `pos`, so `tape.nth (x - pos)`
is the genuine content of cell `x`. -/
def absSym (h : HistoryEntry l s) (x : ℤ) : Symbol s := h.cfg.tape.nth (x - h.pos)

@[simp] lemma absSym_head (h : HistoryEntry l s) : absSym h h.pos = h.cfg.tape.head := by
  simp [absSym, Turing.Tape.nth_zero]

/-- A single write+move on a tape, expressed via `nth`. -/
lemma write_move_nth (T : Turing.Tape (Symbol s)) (sym : Symbol s) (dir : Turing.Dir) (k : ℤ) :
    ((T.write sym).move dir).nth k =
      if k + dirDelta dir = 0 then sym else T.nth (k + dirDelta dir) := by
  have hd : ((T.write sym).move dir).nth k = (T.write sym).nth (k + dirDelta dir) := by
    cases dir
    · exact Turing.Tape.move_left_nth _ _
    · exact Turing.Tape.move_right_nth _ _
  rw [hd]
  by_cases hk : k + dirDelta dir = 0
  · rw [ite_eq_left hk, hk, Turing.Tape.write_nth_zero]
  · rw [ite_eq_right hk, Turing.Tape.write_nth_of_ne_zero _ _ hk]

/-- Decode a successful `step?`: it is a genuine machine step, writing `sym`, moving `dir`. -/
lemma step?_eq_some {M : Machine l s} {h h' : HistoryEntry l s} (hstep : step? M h = some h') :
    ∃ sym dir st, M.get h.cfg.state h.cfg.tape.head = .next sym dir st ∧
      h'.cfg.state = st ∧
      h'.cfg.tape = (h.cfg.tape.write sym).move dir ∧
      h'.pos = h.pos + dirDelta dir := by
  unfold step? at hstep
  cases hget : M.get h.cfg.state h.cfg.tape.head with
  | halt => rw [hget] at hstep; cases hstep
  | next sym dir st =>
      rw [hget] at hstep
      cases hstep
      exact ⟨sym, dir, st, rfl, rfl, rfl, rfl⟩

/-- The absolute step relation: stepping changes only the cell under the head,
writing the symbol `sym` determined by the transition. -/
lemma absSym_step {M : Machine l s} {h h' : HistoryEntry l s} (hstep : step? M h = some h') :
    ∃ sym dir st, M.get h.cfg.state h.cfg.tape.head = .next sym dir st ∧
      h'.cfg.state = st ∧ h'.pos = h.pos + dirDelta dir ∧
      ∀ x, absSym h' x = if x = h.pos then sym else absSym h x := by
  obtain ⟨sym, dir, st, hget, hst, htape, hpos⟩ := step?_eq_some hstep
  refine ⟨sym, dir, st, hget, hst, hpos, fun x => ?_⟩
  rw [absSym, htape, hpos, write_move_nth, sub_add_eq_sub_sub, sub_add_cancel]
  by_cases hx : x = h.pos
  · subst hx; rw [sub_self, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (sub_ne_zero.mpr hx), ite_eq_right hx, absSym]

/-- A successful `step?` is a genuine machine step on the underlying configurations. -/
lemma step?_step {M : Machine l s} {h h' : HistoryEntry l s} (hstep : step? M h = some h') :
    (h.cfg -[M]-> h'.cfg) := by
  obtain ⟨sym, dir, st, hget, hst, htape, _⟩ := step?_eq_some hstep
  show M.step h.cfg = some h'.cfg
  simp only [Machine.step, hget, ← hst, ← htape]

/-- **Replay engine.** Any configuration with the *same control state and head symbol* as `h`
takes the *same* transition `h` does (same written symbol, move direction, next state, and head
displacement).  This is the determinism that drives the translated cycle: a shifted copy of a
window position replays it verbatim. -/
lemma step?_replay {M : Machine l s} {h g h' : HistoryEntry l s}
    (hstep : step? M h = some h')
    (hstate : g.cfg.state = h.cfg.state) (hhead : g.cfg.tape.head = h.cfg.tape.head) :
    ∃ sym dir st, M.get h.cfg.state h.cfg.tape.head = .next sym dir st ∧
      step? M g = some { cfg := { state := st, tape := (g.cfg.tape.write sym).move dir },
                         pos := g.pos + dirDelta dir } := by
  obtain ⟨sym, dir, st, hget, _, _, _⟩ := step?_eq_some hstep
  exact ⟨sym, dir, st, hget, by unfold step?; rw [hstate, hhead, hget]⟩

/-! ### Translated-cycler certificate

`run` returns `true` exactly when it discovers a *translated cycler*: two consecutive length-`p`
windows of the execution history that agree, step by step, on the control state and head symbol,
together with a blank "leading edge" in the direction of the net head shift `d`.  We package those
facts as `LoopCert`. -/

/-- The net head displacement over one window. -/
def LoopCert.shift (f : ℕ → HistoryEntry l s) (p : ℕ) : Int := (f (2 * p)).pos - (f p).pos

/-- A translated-cycler certificate, extracted from a successful `run`.

* `f 0, f 1, …, f (2*p)` is a genuine run of `M` (via `step?`);
* `f 0` is reachable from the initial configuration;
* the two windows `f 0 … f p` and `f p … f (2*p)` agree on `(state, head symbol)` at every
  aligned position (`matchSH`);
* `base` records the blank-edge / position condition checked by `baseLoopCheck` for the net
  shift `shift f p`. -/
structure LoopCert (M : Machine l s) where
  f : ℕ → HistoryEntry l s
  p : ℕ
  hp : 1 ≤ p
  reach : (TM.Table.init : Config l s) -[M]->* (f 0).cfg
  traj : ∀ i, i < 2 * p → step? M (f i) = some (f (i + 1))
  matchSH : ∀ j, j ≤ p →
    (f j).cfg.state = (f (j + p)).cfg.state ∧ (f j).cfg.tape.head = (f (j + p)).cfg.tape.head
  base : baseLoopCheck (f p) (f 0) 0 (LoopCert.shift f p) = true

/-- **Determinism replay.** Because the two windows agree on `(state, head symbol)` at aligned
positions (`matchSH`), they execute *the same* transition there: identical written symbol, move
direction and next state, and hence identical per-step head displacement.  This is the engine that
makes the period repeat. -/
theorem LoopCert.window_replay {M : Machine l s} (c : LoopCert M) {j : ℕ} (hj : j < c.p) :
    ∃ sym dir st,
      M.get (c.f j).cfg.state (c.f j).cfg.tape.head = .next sym dir st ∧
      M.get (c.f (j + c.p)).cfg.state (c.f (j + c.p)).cfg.tape.head = .next sym dir st ∧
      (c.f (j + 1)).pos = (c.f j).pos + dirDelta dir ∧
      (c.f (j + c.p + 1)).pos = (c.f (j + c.p)).pos + dirDelta dir := by
  obtain ⟨hst, hhd⟩ := c.matchSH j (Nat.le_of_lt hj)
  have hj2 : j < 2 * c.p := by rw [Nat.two_mul]; exact Nat.lt_add_right c.p hj
  have hjp2 : j + c.p < 2 * c.p := by rw [Nat.two_mul]; exact Nat.add_lt_add_right hj c.p
  obtain ⟨sym, dir, st, hget, _, _, hpos⟩ := step?_eq_some (c.traj j hj2)
  obtain ⟨sym', dir', st', hget', _, _, hpos'⟩ := step?_eq_some (c.traj (j + c.p) hjp2)
  have key : (Stmt.next sym dir st : Stmt l s) = .next sym' dir' st' := by
    rw [← hget, ← hget', hst, hhd]
  cases key
  exact ⟨sym, dir, st, hget, hget', hpos, hpos'⟩

/-- **Constant window shift.** The head displacement between aligned positions of the two windows
is the same constant `d` everywhere (telescoping `window_replay`).  In particular the two ways of
reading off the net shift agree: `(f p).pos - (f 0).pos = (f (2p)).pos - (f p).pos`. -/
theorem LoopCert.pos_window_const {M : Machine l s} (c : LoopCert M) :
    ∀ j, j ≤ c.p → (c.f (j + c.p)).pos - (c.f j).pos = (c.f c.p).pos - (c.f 0).pos
  | 0, _ => by rw [Nat.zero_add]
  | j + 1, hj => by
      obtain ⟨_, dir, _, _, _, hp1, hp2⟩ := c.window_replay (j := j) (Nat.lt_of_succ_le hj)
      rw [Nat.succ_add, hp2, hp1, add_sub_add_right_eq_sub]
      exact c.pos_window_const j (Nat.le_of_succ_le hj)

/-- The net shift read off after the windows equals the net shift before them. -/
theorem LoopCert.shift_eq {M : Machine l s} (c : LoopCert M) :
    LoopCert.shift c.f c.p = (c.f c.p).pos - (c.f 0).pos := by
  simpa [LoopCert.shift, Nat.two_mul] using c.pos_window_const c.p (Nat.le_refl _)

/-! ### Shift-agreement invariant

The engine of the non-halting proof. `AgreeShift d Reg b a` says config `b` is config `a`
translated to the right by `d`: same control state, head displaced by `d`, and the absolute tape
content of `b` at `x + d` is a verbatim copy of `a`'s content at `x` for every `x` in the region
`Reg`.  The key facts are that the heads then agree (`head_eq`) and that the relation is preserved
by one machine step on both configs (`step`).  Iterating `step` turns one window of replay into an
infinite periodic run.  The region `Reg` lets the same engine cover right-translation (`Reg = (m ≤
·)`), left-translation (`Reg = (· ≤ M)`) and pure cycles (`Reg = True`). -/

/-- `b` is `a` translated right by `d`, with the tapes agreeing (shifted) on the region `Reg`. -/
def AgreeShift (d : ℤ) (Reg : ℤ → Prop) (b a : HistoryEntry l s) : Prop :=
  b.cfg.state = a.cfg.state ∧ b.pos = a.pos + d ∧
    ∀ x, Reg x → absSym b (x + d) = absSym a x

/-- Under `AgreeShift`, the two heads read the same symbol (when `a`'s head is in the region). -/
lemma AgreeShift.head_eq {d : ℤ} {Reg : ℤ → Prop} {b a : HistoryEntry l s}
    (hag : AgreeShift d Reg b a) (hRa : Reg a.pos) :
    b.cfg.tape.head = a.cfg.tape.head := by
  obtain ⟨_, hpos, hag3⟩ := hag
  rw [← absSym_head b, ← absSym_head a, hpos]
  exact hag3 a.pos hRa

/-- **One-step preservation.** If `b` is `a` shifted by `d` and `a` steps, then `b` takes the same
transition (by determinism) and the resulting configs are again shifted by `d`. -/
lemma AgreeShift.step {M : Machine l s} {d : ℤ} {Reg : ℤ → Prop} {a a' b : HistoryEntry l s}
    (hag : AgreeShift d Reg b a) (hRa : Reg a.pos) (ha : step? M a = some a') :
    ∃ b', step? M b = some b' ∧ AgreeShift d Reg b' a' := by
  have hhead : b.cfg.tape.head = a.cfg.tape.head := hag.head_eq hRa
  obtain ⟨hstate, hpos, hag3⟩ := hag
  obtain ⟨symA, dirA, stA, hgetA, hstA, hposA, habsA⟩ := absSym_step ha
  obtain ⟨_, _, _, _, hbstep⟩ := step?_replay ha hstate hhead
  refine ⟨_, hbstep, ?_⟩
  obtain ⟨symB, dirB, stB, hgetB, hstB, hposB, habsB⟩ := absSym_step hbstep
  rw [hstate, hhead, hgetA] at hgetB
  cases hgetB
  refine ⟨hstB.trans hstA.symm, by rw [hposB, hposA, hpos, add_right_comm], fun x hx => ?_⟩
  rw [habsB, habsA]
  by_cases hxa : x = a.pos
  · rw [ite_eq_left (by rw [hpos, hxa]), ite_eq_left hxa]
  · rw [ite_eq_right (fun h => hxa (add_right_cancel (h.trans hpos))), ite_eq_right hxa]
    exact hag3 x hx

/-- Cells right of the head are blank when the right side of the tape is the default `ListBlank`. -/
lemma absSym_of_right_blank {h : HistoryEntry l s} (hR : h.cfg.tape.right = default) :
    ∀ x, h.pos < x → absSym h x = (default : Symbol s) := by
  intro x hx
  have hn : x - h.pos = (((x - h.pos - 1).toNat + 1 : ℕ) : ℤ) := by omega
  show h.cfg.tape.nth (x - h.pos) = default
  rw [hn]; change h.cfg.tape.right.nth _ = default; rw [hR, Turing.ListBlank.default_nth]

/-- Cells left of the head are blank when the left side of the tape is the default `ListBlank`. -/
lemma absSym_of_left_blank {h : HistoryEntry l s} (hL : h.cfg.tape.left = default) :
    ∀ x, x < h.pos → absSym h x = (default : Symbol s) := by
  intro x hx
  have hn : x - h.pos = -(((h.pos - x - 1).toNat + 1 : ℕ) : ℤ) := by omega
  show h.cfg.tape.nth (x - h.pos) = default
  rw [hn]; change h.cfg.tape.left.nth _ = default; rw [hL, Turing.ListBlank.default_nth]

/-- A cell never visited by a `step?`-run keeps its content. -/
lemma absSym_const_of_unvisited {M : Machine l s} {e : ℕ → HistoryEntry l s} {x : ℤ} {a : ℕ} :
    ∀ k, (∀ i, i < k → step? M (e (a + i)) = some (e (a + i + 1))) →
      (∀ i, i < k → (e (a + i)).pos ≠ x) →
      absSym (e (a + k)) x = absSym (e a) x
  | 0, _, _ => rfl
  | k + 1, hrun, hvis => by
      obtain ⟨_, _, _, _, _, _, habs⟩ := absSym_step (hrun k (Nat.lt_succ_self k))
      rw [← Nat.add_assoc, habs x, ite_eq_right (Ne.symm (hvis k (Nat.lt_succ_self k)))]
      exact absSym_const_of_unvisited k (fun i hi => hrun i (Nat.lt_succ_of_lt hi))
        (fun i hi => hvis i (Nat.lt_succ_of_lt hi))

/-! ### Discrete intermediate-value theorem for ±1 paths

A path that steps by `±1` and brackets a value `z` (some index is `≤ z`, some is `≥ z`) must hit
`z`.  Used to show that the head's visited cells form a contiguous interval, so any unvisited cell
in range lies strictly beyond every visited cell on one side. -/

private lemma int_path_crosses {q : ℕ → ℤ} :
    ∀ n, (∀ i, i < n → q (i + 1) = q i + 1 ∨ q (i + 1) = q i - 1) →
      ∀ z : ℤ, q 0 ≤ z → z ≤ q n → ∃ k, k ≤ n ∧ q k = z
  | 0, _, z, h0, hn => ⟨0, Nat.le_refl _, le_antisymm h0 hn⟩
  | n + 1, hstep, z, h0, hn => by
      by_cases hzn : z ≤ q n
      · obtain ⟨k, hk, hqk⟩ := int_path_crosses n (fun i hi => hstep i (Nat.lt_succ_of_lt hi)) z h0 hzn
        exact ⟨k, Nat.le_succ_of_le hk, hqk⟩
      · rcases hstep n (Nat.lt_succ_self n) with h | h <;> exact ⟨n + 1, Nat.le_refl _, by omega⟩

private lemma int_path_bracket {q : ℕ → ℤ} {K : ℕ}
    (hstep : ∀ i, i < K → q (i + 1) = q i + 1 ∨ q (i + 1) = q i - 1) :
    ∀ a b, a ≤ K → b ≤ K → ∀ z : ℤ, q a ≤ z → z ≤ q b → ∃ k, k ≤ K ∧ q k = z := by
  intro a b ha hb z hza hzb
  rcases Nat.le_total a b with hab | hab
  · obtain ⟨k, hk, hqk⟩ :=
      int_path_crosses (q := fun i => q (a + i)) (b - a)
        (fun i hi => hstep (a + i) (by omega)) z (by simpa using hza)
        (by rwa [Nat.add_sub_of_le hab])
    exact ⟨a + k, by omega, hqk⟩
  · obtain ⟨k, hk, hqk⟩ :=
      int_path_crosses (q := fun i => -q (b + i)) (a - b)
        (fun i hi => by
          rcases hstep (b + i) (by omega) with h | h
          · exact Or.inr (by rw [← Nat.add_assoc, h]; omega)
          · exact Or.inl (by rw [← Nat.add_assoc, h]; omega))
        (-z) (by simpa using Int.neg_le_neg hzb)
        (by rw [Nat.add_sub_of_le hab]; exact Int.neg_le_neg hza)
    exact ⟨b + k, by omega, Int.neg_inj.mp hqk⟩

/-! ### Two-window agreement (last-write argument)

`window_pair_inv` compares the two recorded length-`p` windows `f 0 … f p` and `f p … f (2p)`.
The two windows take identical transitions (`hwsym`: equal written symbols at positions shifted by
`d`), so at every cell *visited* in the first window the second window (shifted by `d`) reproduces
the same content; *unvisited* cells stay at their starting value in both windows.  This is the
clean (no last-write bookkeeping) form: at step `k`, visited and unvisited cells are tracked
separately. -/

private lemma window_pair_inv {M : Machine l s} {f : ℕ → HistoryEntry l s} {p : ℕ} {d : ℤ}
    (hrun1 : ∀ i, i < p → step? M (f i) = some (f (i + 1)))
    (hrun2 : ∀ i, i < p → step? M (f (p + i)) = some (f (p + i + 1)))
    (hposd : ∀ i, i < p → (f (p + i)).pos = (f i).pos + d)
    (hwsym : ∀ i, i < p →
        absSym (f (p + i + 1)) ((f (p + i)).pos) = absSym (f (i + 1)) ((f i).pos)) :
    ∀ k, k ≤ p → ∀ x : ℤ,
      ((∃ i, i < k ∧ (f i).pos = x) → absSym (f (p + k)) (x + d) = absSym (f k) x) ∧
      ((∀ i, i < k → (f i).pos ≠ x) →
        absSym (f (p + k)) (x + d) = absSym (f p) (x + d) ∧ absSym (f k) x = absSym (f 0) x)
  | 0, _, _ => ⟨fun ⟨_, hi, _⟩ => (Nat.not_lt_zero _ hi).elim, fun _ => ⟨rfl, rfl⟩⟩
  | k + 1, hk, x => by
      have hkp : k < p := Nat.lt_of_succ_le hk
      rw [← Nat.add_assoc]
      obtain ⟨s1, _, _, _, _, _, ha1⟩ := absSym_step (hrun1 k hkp)
      obtain ⟨s2, _, _, _, _, _, ha2⟩ := absSym_step (hrun2 k hkp)
      have hpk : (f (p + k)).pos = (f k).pos + d := hposd k hkp
      have hs : s1 = s2 := by
        have hw := hwsym k hkp
        simpa only [ha1, ha2, ↓reduceIte] using hw.symm
      have ihk := window_pair_inv hrun1 hrun2 hposd hwsym k (Nat.le_of_succ_le hk) x
      constructor
      · intro ⟨i, hi, hix⟩
        rw [ha2 (x + d), ha1 x]
        by_cases hxk : x = (f k).pos
        · rw [ite_eq_left (by rw [hpk, hxk]), ite_eq_left hxk, hs]
        · rw [ite_eq_right (fun h => hxk (add_right_cancel (h.trans hpk))), ite_eq_right hxk]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hik | rfl
          · exact ihk.1 ⟨i, hik, hix⟩
          · exact (hxk hix.symm).elim
      · intro hun
        have hxk : x ≠ (f k).pos := Ne.symm (hun k (Nat.lt_succ_self k))
        obtain ⟨ihu1, ihu2⟩ := ihk.2 (fun i hi => hun i (Nat.lt_succ_of_lt hi))
        rw [ha2 (x + d), ha1 x,
            ite_eq_right (fun h => hxk (add_right_cancel (h.trans hpk))), ite_eq_right hxk]
        exact ⟨ihu1, ihu2⟩

/-! ### The infinite periodic extension

`gExt M a` runs `M` forever from `a` via `step?` (stalling on `none`).  The construction lemma
`loopCert_nonHalting_aux` shows that, once the second window is a `d`-shift of the first
(`hbase`) and the shift region is preserved (`hRegClosed`, `hregf2`), every `step?` succeeds, so
the run is genuinely infinite and the machine never halts. -/

private def gExt (M : Machine l s) (a : HistoryEntry l s) : ℕ → HistoryEntry l s
  | 0 => a
  | n + 1 => (step? M (gExt M a n)).getD (gExt M a n)

/-- **The construction.** Given the recorded double window `f 0 … f (2p)`, a region `Reg` closed
under `+d` containing all recorded head positions, and the base shift `AgreeShift d Reg (f 2p)
(f p)`, the extension never halts: each window replays the previous one shifted by `d`. -/
private lemma loopCert_nonHalting_aux {M : Machine l s} {f : ℕ → HistoryEntry l s} {p : ℕ} {d : ℤ}
    {Reg : ℤ → Prop}
    (hp : 1 ≤ p)
    (hrun : ∀ i, i < 2 * p → step? M (f i) = some (f (i + 1)))
    (hRegClosed : ∀ x, Reg x → Reg (x + d))
    (hregf2 : ∀ i, i ≤ 2 * p → Reg (f i).pos)
    (hbase : AgreeShift d Reg (f (2 * p)) (f p)) :
    ¬ M.halts (f 0).cfg := by
  set g := gExt M (f 0)
  have gf : ∀ n, n ≤ 2 * p → g n = f n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn
        change (step? M (g n)).getD (g n) = f (n + 1)
        rw [ih (Nat.le_of_succ_le hn), hrun n (Nat.lt_of_succ_le hn), Option.getD_some]
  have key : ∀ n, (step? M (g n) = some (g (n + 1))) ∧ Reg (g n).pos ∧
      (2 * p ≤ n → AgreeShift d Reg (g n) (g (n - p))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      have hAS : 2 * p ≤ n → AgreeShift d Reg (g n) (g (n - p)) := by
        intro hn
        rcases Nat.lt_or_eq_of_le hn with hlt | rfl
        · have hn1 : n - 1 < n := by omega
          have hnp : n - 1 - p < n := by omega
          obtain ⟨b', hb'step, hb'AS⟩ :=
            AgreeShift.step ((IH _ hn1).2.2 (by omega)) (IH _ hnp).2.1 (IH _ hnp).1
          have hb'eq : b' = g n := by
            have h1 := Option.some.inj (hb'step.symm.trans (IH _ hn1).1)
            rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h1
          rwa [show n - 1 - p + 1 = n - p from by omega, hb'eq] at hb'AS
        · rw [gf (2 * p) (Nat.le_refl _), show 2 * p - p = p from by omega,
              gf p (by rw [Nat.two_mul]; exact Nat.le_add_left p p)]
          exact hbase
      have hReg : Reg (g n).pos := by
        rcases Nat.lt_or_ge (2 * p) n with hlt | hle
        · rw [(hAS (Nat.le_of_lt hlt)).2.1]
          exact hRegClosed _ (IH (n - p) (by omega)).2.1
        · rw [gf n hle]; exact hregf2 n hle
      have hStep : step? M (g n) = some (g (n + 1)) := by
        rcases Nat.lt_or_ge n (2 * p) with hlt | hge
        · rw [gf n (Nat.le_of_lt hlt), hrun n hlt, gf (n + 1) hlt]
        · obtain ⟨b', hb'step, _⟩ :=
            AgreeShift.step (hAS hge) (IH (n - p) (by omega)).2.1 (IH (n - p) (by omega)).1
          have hgb : g (n + 1) = b' := by
            change (step? M (g n)).getD (g n) = b'; rw [hb'step, Option.getD_some]
          rwa [hgb]
      exact ⟨hStep, hReg, hAS⟩
  have hmulti : ∀ n, (g 0).cfg -[M]{n}-> (g n).cfg := by
    intro n; induction n with
    | zero => exact .refl
    | succ n ih => exact Machine.Multistep.tail ih (step?_step (key n).1)
  rintro ⟨kf, hkf⟩
  exact Machine.halts_in.exceeds hkf (Nat.lt_succ_self kf) (hmulti (kf + 1))

/-- **Core correctness (translated-cycler non-halting).**

Given a `LoopCert`, the machine does not halt from `f 0`.

Mathematical content: by `matchSH` the second window replays the first one transition for transition
(determinism), so the head shifts by a fixed `d := shift f p` per period and the same finite block of
the tape is reproduced, translated by `d`.  The blank leading edge recorded in `base` guarantees that
every cell the head newly enters is blank, so the period repeats forever.

This is the genuinely hard geometric fact; it is the same mathematical content proved (in the
Ticking-wrapper representation) by `ticking_extends_start_model` / `fresh_cell_is_bot` in
`Deciders/TranslatedCyclers/`.  Here we prove it directly in the absolute-tape representation via a
`ClosedSet` of shifted window-start configurations; the supporting machinery (`absSym`,
`absSym_step`) is the foundation. -/
theorem LoopCert.nonHalting {M : Machine l s} (c : LoopCert M) :
    ¬ M.halts (c.f 0).cfg := by
  set d : ℤ := (c.f c.p).pos - (c.f 0).pos with hd
  have hp : 1 ≤ c.p := c.hp
  have hrun1 : ∀ i, i < c.p → step? M (c.f i) = some (c.f (i + 1)) :=
    fun i hi => c.traj i (by rw [Nat.two_mul]; exact Nat.lt_add_right c.p hi)
  have hrun2 : ∀ i, i < c.p → step? M (c.f (c.p + i)) = some (c.f (c.p + i + 1)) :=
    fun i hi => c.traj (c.p + i) (by rw [Nat.two_mul]; exact Nat.add_lt_add_left hi c.p)
  have hposd : ∀ i, i < c.p → (c.f (c.p + i)).pos = (c.f i).pos + d := by
    intro i hi
    have h := c.pos_window_const i (Nat.le_of_lt hi)
    rw [Nat.add_comm c.p i]; exact eq_add_of_sub_eq' h
  have hwsym : ∀ i, i < c.p →
      absSym (c.f (c.p + i + 1)) ((c.f (c.p + i)).pos) = absSym (c.f (i + 1)) ((c.f i).pos) := by
    intro i hi
    obtain ⟨sym, _, _, hg1, hg2, _, _⟩ := c.window_replay (j := i) hi
    obtain ⟨symA, _, _, hgA, _, _, haA⟩ := absSym_step (hrun1 i hi)
    obtain ⟨symB, _, _, hgB, _, _, haB⟩ := absSym_step (hrun2 i hi)
    rw [haA, haB, ite_eq_left rfl, ite_eq_left rfl]
    rw [hg1] at hgA; cases hgA
    rw [Nat.add_comm c.p i, hg2] at hgB; cases hgB; rfl
  have hsteps : ∀ i, i < c.p - 1 →
      (c.f (i + 1)).pos = (c.f i).pos + 1 ∨ (c.f (i + 1)).pos = (c.f i).pos - 1 := by
    intro i hi
    obtain ⟨_, dir, _, _, _, hpos, _⟩ := absSym_step (hrun1 i (by omega))
    cases dir
    · exact Or.inr hpos
    · exact Or.inl hpos
  have Jp := window_pair_inv hrun1 hrun2 hposd hwsym c.p (Nat.le_refl _)
  have hstate2 : (c.f (2 * c.p)).cfg.state = (c.f c.p).cfg.state := by
    simpa only [Nat.two_mul] using (c.matchSH c.p (Nat.le_refl _)).1.symm
  have hpos2 : (c.f (2 * c.p)).pos = (c.f c.p).pos + d :=
    eq_add_of_sub_eq' c.shift_eq
  have houtside : ∀ x : ℤ, (∀ i, i < c.p → (c.f i).pos ≠ x) →
      (∀ i, i < c.p → x < (c.f i).pos) ∨ (∀ i, i < c.p → (c.f i).pos < x) := by
    intro x hvis
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨a, ha, hax⟩, ⟨b, hb', hxb⟩⟩ := hcon
    obtain ⟨k, hk, hkx⟩ :=
      int_path_bracket (q := fun i => (c.f i).pos) (K := c.p - 1) hsteps a b
        (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb') x hax hxb
    exact hvis k (by omega) hkx
  have mkbase : ∀ Reg : ℤ → Prop,
      (∀ x, Reg x → (∀ i, i < c.p → (c.f i).pos ≠ x) →
        absSym (c.f c.p) (x + d) = absSym (c.f 0) x) →
      AgreeShift d Reg (c.f (2 * c.p)) (c.f c.p) := by
    intro Reg hunv
    refine ⟨hstate2, hpos2, fun x hRx => ?_⟩
    rw [Nat.two_mul]
    by_cases hvis : ∃ i, i < c.p ∧ (c.f i).pos = x
    · exact (Jp x).1 hvis
    · have hvis' : ∀ i, i < c.p → (c.f i).pos ≠ x := fun i hi hix => hvis ⟨i, hi, hix⟩
      obtain ⟨hA, hB⟩ := (Jp x).2 hvis'
      rw [hA, hB]; exact hunv x hRx hvis'
  have hwin : ∀ j, j ≤ 2 * c.p → ∃ i, i < c.p ∧
      ((c.f j).pos = (c.f i).pos ∨ (c.f j).pos = (c.f i).pos + d ∨
        (c.f j).pos = (c.f i).pos + 2 * d) := by
    intro j hj
    rcases Nat.lt_or_ge j c.p with h | h
    · exact ⟨j, h, Or.inl rfl⟩
    · rcases Nat.lt_or_eq_of_le hj with h2 | rfl
      · refine ⟨j - c.p, by omega, Or.inr (Or.inl ?_)⟩
        have := hposd (j - c.p) (by omega)
        rwa [Nat.add_sub_of_le h] at this
      · refine ⟨0, hp, Or.inr (Or.inr ?_)⟩
        rw [hpos2, show (c.f c.p).pos = (c.f 0).pos + d from eq_add_of_sub_eq' rfl,
            Int.two_mul, add_assoc]
  have finish_blank : ∀ x : ℤ, absSym (c.f 0) x = default → absSym (c.f 0) (x + d) = default →
      (∀ i, i < c.p → (c.f i).pos ≠ x + d) → absSym (c.f c.p) (x + d) = absSym (c.f 0) x := by
    intro x hbx hbxd hne
    have hconst := absSym_const_of_unvisited (e := c.f) (x := x + d) (a := 0) c.p
      (fun i hi => by simpa only [Nat.zero_add] using hrun1 i hi)
      (fun i hi => by simpa only [Nat.zero_add] using hne i hi)
    rw [Nat.zero_add] at hconst
    rw [hconst, hbxd, hbx]
  have hb := c.base
  rw [c.shift_eq, ← hd] at hb
  simp only [baseLoopCheck, beq_self_eq_true, Bool.true_and] at hb
  have hshifted : ∀ (leR ltR : ℤ → ℤ → Prop),
      (∀ a b c, leR a b → leR b c → leR a c) →
      (∀ a b, a = b → leR a b) →
      (∀ a b c, ltR a b → leR b c → ltR a c) →
      (∀ a b, ltR a b → ¬ leR b a) →
      (∀ a b, ltR a b → a ≠ b) →
      (∀ y, leR y (y + d)) →
      (∀ x, (∀ i, i < c.p → (c.f i).pos ≠ x) →
        (∀ i, i < c.p → ltR (c.f i).pos x) ∨ (∀ i, i < c.p → ltR x (c.f i).pos)) →
      (∀ x, ltR (c.f 0).pos x → absSym (c.f 0) x = default) →
      ¬ M.halts (c.f 0).cfg := by
    intro leR ltR htrans hrefl hlt_le hnot hne hstepD hout hblank
    refine loopCert_nonHalting_aux (Reg := fun x => ∃ i, i < c.p ∧ leR (c.f i).pos x)
      hp c.traj (fun x ⟨i, hi, hix⟩ => ⟨i, hi, htrans _ _ _ hix (hstepD x)⟩)
      (fun j hj => by
        obtain ⟨i, hi, h | h | h⟩ := hwin j hj
        · exact ⟨i, hi, hrefl _ _ h.symm⟩
        · exact ⟨i, hi, h ▸ hstepD _⟩
        · exact ⟨i, hi, h ▸ by rw [Int.two_mul, ← add_assoc]; exact htrans _ _ _ (hstepD _) (hstepD _)⟩)
      (mkbase _ (fun x ⟨i, hi, hix⟩ hvis' => ?_))
    rcases hout x hvis' with hfar | hnear
    · exact finish_blank x (hblank x (hfar 0 hp))
        (hblank (x + d) (hlt_le _ _ _ (hfar 0 hp) (hstepD x)))
        (fun j hj => hne _ _ (hlt_le _ _ _ (hfar j hj) (hstepD x)))
    · exact absurd hix (hnot _ _ (hnear i hi))
  rcases lt_trichotomy d 0 with hdneg | hdzero | hdpos
  · rw [ite_eq_right (ne_of_lt hdneg), ite_eq_right (not_lt.mpr (le_of_lt hdneg)),
        Bool.and_eq_true] at hb
    have hnvl : (c.f 0).cfg.tape.left = default := by
      simpa only [noVisitedLeft, decide_eq_true_eq] using hb.1
    exact hshifted (fun a b => b ≤ a) (fun a b => b < a)
      (fun _ _ _ h1 h2 => le_trans h2 h1) (fun _ _ h => le_of_eq h.symm)
      (fun _ _ _ h1 h2 => lt_of_le_of_lt h2 h1) (fun _ _ h => not_le.mpr h)
      (fun _ _ h => ne_of_gt h)
      (fun y => by have := Int.add_le_add_left (le_of_lt hdneg) y; simpa using this)
      houtside (absSym_of_left_blank hnvl)
  · refine loopCert_nonHalting_aux (Reg := fun _ => True) hp c.traj (fun _ _ => trivial)
      (fun _ _ => trivial) (mkbase _ (fun x _ hvis' => ?_))
    rw [hdzero, add_zero]; exact ((Jp x).2 hvis').2
  · rw [ite_eq_right (ne_of_gt hdpos), ite_eq_left hdpos, Bool.and_eq_true] at hb
    have hnvr : (c.f 0).cfg.tape.right = default := by
      simpa only [noVisitedRight, decide_eq_true_eq] using hb.1
    exact hshifted (· ≤ ·) (· < ·)
      (fun _ _ _ => le_trans) (fun _ _ h => le_of_eq h)
      (fun _ _ _ => lt_of_lt_of_le) (fun _ _ h => not_le.mpr h)
      (fun _ _ h => ne_of_lt h)
      (fun y => by have := Int.add_le_add_left (le_of_lt hdpos) y; simpa using this)
      (fun x h => (houtside x h).symm) (absSym_of_right_blank hnvr)

/-! ### Decoding a successful `run` into a `LoopCert`

The decode side.  `gExt M ⟨init,0⟩` is the canonical run; `hbHist g k = [g (k-1), …, g 0]` is the
history list the search accumulates.  `runFrom_sound` shows a successful `run` realizes the full
forward run and reaches `findLoop10`; `findLoop1_sound`/`verifyLoop1_sound` extract the period `p`,
the step-by-step window match (`matchSH`) and the base condition. -/

/-- The history list accumulated by `runFrom`, newest first: `[g (k-1), …, g 0]`. -/
private def hbHist (g : ℕ → HistoryEntry l s) : ℕ → List (HistoryEntry l s)
  | 0 => []
  | k + 1 => g k :: hbHist g k

/-- `runFrom` soundness: a successful run is a genuine forward run reaching `findLoop10`. -/
private lemma runFrom_sound {M : Machine l s} (g : ℕ → HistoryEntry l s)
    (hg : ∀ i, g (i + 1) = (step? M (g i)).getD (g i)) :
    ∀ fuel k, runFrom M fuel (g k) (hbHist g k) = true →
      (∀ i, k ≤ i → i < k + fuel → step? M (g i) = some (g (i + 1))) ∧
      findLoop10 (g (k + fuel)) (g (k + fuel - 1)) (hbHist g (k + fuel - 1)) = true
  | 0, _, h => by cases h
  | 1, k, h => by
      simp only [runFrom] at h
      cases hs : step? M (g k) with
      | none => rw [hs] at h; cases h
      | some w =>
          have hw : g (k + 1) = w := by rw [hg k, hs, Option.getD_some]
          rw [← hw] at hs; rw [hs] at h
          refine ⟨fun i hi1 hi2 => ?_, h⟩
          obtain rfl : i = k := Nat.le_antisymm (Nat.le_of_lt_succ hi2) hi1
          exact hs
  | fuel + 2, k, h => by
      simp only [runFrom] at h
      cases hs : step? M (g k) with
      | none => rw [hs] at h; cases h
      | some w =>
          have hw : g (k + 1) = w := by rw [hg k, hs, Option.getD_some]
          rw [← hw] at hs; rw [hs] at h
          obtain ⟨hsteprec, hfloop⟩ := runFrom_sound g hg (fuel + 1) (k + 1) h
          refine ⟨fun i hi1 hi2 => ?_, by rwa [Nat.succ_add] at hfloop⟩
          rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
          · exact hs
          · exact hsteprec i hlt (by rwa [Nat.succ_add])

/-- `verifyLoop1` soundness: walking the two tracks `g a, g (a-1), …` and `g b, g (b-1), …`
backward, the loop check succeeds at some depth `t ≥ m` where the base condition holds and every
aligned pair up to `t` agrees on state and head. -/
private lemma verifyLoop1_sound (g : ℕ → HistoryEntry l s) (dpos : ℤ) :
    ∀ b a m, b < a → verifyLoop1 (g a) (g b) (hbHist g a) (hbHist g b) m dpos = true →
      ∃ t, t ≤ b ∧ m ≤ t ∧ baseLoopCheck (g (a - t)) (g (b - t)) 0 dpos = true ∧
        (∀ j, j ≤ t → sameStateHead (g (a - j)) (g (b - j)) = true)
  | 0, a + 1, m, _, hv => by
      simp only [hbHist, verifyLoop1, Bool.and_eq_true] at hv
      have hm : m = 0 := by
        have h := hv.2; simp only [baseLoopCheck, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
      subst hm
      exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, hv.2, fun j hj => by
        cases Nat.eq_zero_of_le_zero hj; exact hv.1⟩
  | b + 1, a + 1, m, hab, hv => by
      simp only [hbHist, verifyLoop1, Bool.and_eq_true, Bool.or_eq_true] at hv
      rcases hv.2 with hbase | hrec
      · have hm : m = 0 := by
          have h := hbase; simp only [baseLoopCheck, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
        subst hm
        exact ⟨0, Nat.zero_le _, Nat.le_refl 0, hbase, fun j hj => by
          cases Nat.eq_zero_of_le_zero hj; exact hv.1⟩
      · obtain ⟨t', ht'b, ht'm, ht'base, ht'ssh⟩ :=
          verifyLoop1_sound g dpos b a m.pred (Nat.lt_of_succ_lt_succ hab) hrec
        refine ⟨t' + 1, Nat.succ_le_succ ht'b, Nat.le_succ_of_pred_le ht'm, ?_, fun j hj => ?_⟩
        · simpa only [Nat.succ_sub_succ_eq_sub] using ht'base
        · cases j with
          | zero => exact hv.1
          | succ j' => simpa only [Nat.succ_sub_succ_eq_sub] using ht'ssh j' (Nat.le_of_succ_le_succ hj)

/-- `sameStateHead` decoded into the `state`/`head` equalities it asserts. -/
private lemma sameStateHead_eq {a b : HistoryEntry l s} (h : sameStateHead a b = true) :
    a.cfg.state = b.cfg.state ∧ a.cfg.tape.head = b.cfg.tape.head := by
  simpa only [sameStateHead, Bool.and_eq_true, decide_eq_true_eq] using h

/-- **Displacement constancy.** Along two tracks that agree on `(state, head)` at every aligned
position, the head displacement between them is constant.  This is what makes the net shift `dpos`
read off at the front equal the certificate's `shift`. -/
private lemma dispConst {M : Machine l s} (g : ℕ → HistoryEntry l s) {bound p : ℕ}
    (hrun : ∀ i, i < bound → step? M (g i) = some (g (i + 1)))
    {t : ℕ} (ht : p + t ≤ bound)
    (hssh : ∀ j, j ≤ t → sameStateHead (g (bound - j)) (g (bound - p - j)) = true) :
    ∀ j, j ≤ t →
      (g (bound - j)).pos - (g (bound - p - j)).pos
        = (g bound).pos - (g (bound - p)).pos
  | 0, _ => rfl
  | j + 1, hj => by
      have hstepA : step? M (g (bound - (j + 1))) = some (g (bound - j)) := by
        have hr := hrun (bound - (j + 1)) (by omega)
        rwa [show bound - (j + 1) + 1 = bound - j from by omega] at hr
      have hstepB : step? M (g (bound - p - (j + 1))) = some (g (bound - p - j)) := by
        have hr := hrun (bound - p - (j + 1)) (by omega)
        rwa [show bound - p - (j + 1) + 1 = bound - p - j from by omega] at hr
      obtain ⟨hst, hhd⟩ := sameStateHead_eq (hssh (j + 1) hj)
      obtain ⟨_, dirA, _, hgetA, _, hposA, _⟩ := absSym_step hstepA
      obtain ⟨_, dirB, _, hgetB, _, hposB, _⟩ := absSym_step hstepB
      rw [hst, hhd, hgetB] at hgetA
      cases hgetA
      have ih := dispConst g hrun ht hssh j (Nat.le_of_succ_le hj)
      rw [hposA, hposB, add_sub_add_right_eq_sub] at ih
      exact ih

/-- `verifyLoop1` with an empty second list and a nonzero counter never succeeds (the base check
needs the counter to be `0`, and there is no list left to recurse on). -/
private lemma verifyLoop1_nil {h0 h1 : HistoryEntry l s} {L0 : List (HistoryEntry l s)} {n : ℕ}
    {dpos : ℤ} : verifyLoop1 h0 h1 L0 [] (n + 1) dpos = false := by
  cases L0 <;> simp [verifyLoop1, baseLoopCheck]

/-- `findLoop1` is `false` whenever the search reaches its base arm (work-lists too short): that
arm verifies against an empty list with a nonzero counter, which always fails. -/
private lemma findLoop1_base_false {h0 h1 h2 : HistoryEntry l s}
    {ls0 ls1 ls2 : List (HistoryEntry l s)} {n : ℕ}
    (hbase : ls1 = [] ∨ ls2 = [] ∨ ∃ w, ls2 = [w]) :
    findLoop1 h0 h1 h2 ls0 ls1 ls2 n = false := by
  rcases hbase with rfl | rfl | ⟨w, rfl⟩
  · rw [findLoop1] <;> simp [verifyLoop1_nil]
  · cases ls1 <;> (rw [findLoop1] <;> simp [verifyLoop1_nil])
  · cases ls1 <;> (rw [findLoop1] <;> simp [verifyLoop1_nil])

/-- `findLoop1` soundness: a successful tortoise/hare search yields a period `p` for which the
verification step succeeds. -/
private lemma findLoop1_sound (g : ℕ → HistoryEntry l s) {bound : ℕ} :
    ∀ F n, bound - 1 - n ≤ F →
      findLoop1 (g bound) (g (bound - 1 - n)) (g (bound - 2 - 2 * n))
        (hbHist g bound) (hbHist g (bound - 1 - n)) (hbHist g (bound - 2 - 2 * n)) n = true →
      ∃ p, 1 ≤ p ∧ verifyLoop1 (g bound) (g (bound - p)) (hbHist g bound) (hbHist g (bound - p))
             p ((g bound).pos - (g (bound - p)).pos) = true
  | 0, n, hF, hfl => by
      rw [findLoop1_base_false (Or.inl (by rw [Nat.eq_zero_of_le_zero hF]; rfl))] at hfl
      cases hfl
  | F + 1, n, hF, hfl => by
      cases h1 : bound - 1 - n with
      | zero =>
          rw [h1] at hfl
          rw [findLoop1_base_false (Or.inl rfl : hbHist g 0 = [] ∨ _)] at hfl; cases hfl
      | succ a1 =>
          cases h2 : bound - 2 - 2 * n with
          | zero =>
              rw [h2] at hfl
              rw [findLoop1_base_false (Or.inr (Or.inl rfl) : _ ∨ hbHist g 0 = [] ∨ _)] at hfl; cases hfl
          | succ a2' =>
              cases a2' with
              | zero =>
                  rw [h2] at hfl
                  rw [findLoop1_base_false (Or.inr (Or.inr ⟨g 0, rfl⟩) : _ ∨ _ ∨ ∃ w, hbHist g 1 = [w])] at hfl
                  cases hfl
              | succ a2 =>
                  rw [h1, h2] at hfl
                  simp only [hbHist] at hfl
                  rw [findLoop1, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hfl
                  rcases hfl with ⟨⟨_, _⟩, hV⟩ | hR
                  · refine ⟨n + 1, Nat.succ_pos n, ?_⟩
                    rw [show bound - (n + 1) = a1 + 1 from by omega]
                    exact hV
                  · rw [show a1 = bound - 1 - (n + 1) from by omega,
                        show a2 = bound - 2 - 2 * (n + 1) from by omega] at hR
                    exact findLoop1_sound g F (n + 1) (by omega) hR

/-- `findLoop10` soundness: it just sets up the `findLoop1` search at `n = 0`. -/
private lemma findLoop10_sound (g : ℕ → HistoryEntry l s) {bound : ℕ}
    (hb2 : 2 ≤ bound)
    (h : findLoop10 (g bound) (g (bound - 1)) (hbHist g (bound - 1)) = true) :
    ∃ p, 1 ≤ p ∧ verifyLoop1 (g bound) (g (bound - p)) (hbHist g bound) (hbHist g (bound - p))
           p ((g bound).pos - (g (bound - p)).pos) = true := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb2
  exact findLoop1_sound g (b + 1) 0 (Nat.le_refl _) h

/-- **Decoding.** A successful `run` yields a `LoopCert`. -/
theorem loopCert_of_run {M : Machine l s} {bound : ℕ} (h : run bound M = true) :
    Nonempty (LoopCert M) := by
  set g := gExt M (⟨init, 0⟩ : HistoryEntry l s)
  obtain ⟨hsteps0, hfl10⟩ := runFrom_sound g (fun _ => rfl) bound 0 h
  simp only [Nat.zero_add] at hsteps0 hfl10
  have hsteps : ∀ i, i < bound → step? M (g i) = some (g (i + 1)) :=
    fun i hi => hsteps0 i (Nat.zero_le i) hi
  have hb2 : 2 ≤ bound := by
    by_contra hlt
    rw [show bound - 1 = 0 from by omega] at hfl10; cases hfl10
  obtain ⟨p, hp, hV⟩ := findLoop10_sound g hb2 hfl10
  obtain ⟨t, htb, htm, htbase, htssh⟩ :=
    verifyLoop1_sound g ((g bound).pos - (g (bound - p)).pos) (bound - p) bound p (by omega) hV
  have hmulti : ∀ k, k ≤ bound → (g 0).cfg -[M]{k}-> (g k).cfg := by
    intro k; induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
        intro hk
        exact Machine.Multistep.tail (ih (Nat.le_of_succ_le hk))
          (step?_step (hsteps k (Nat.lt_of_succ_le hk)))
  have hdisp := dispConst g hsteps (p := p) (t := t) (by omega) htssh
  refine ⟨{
    f := fun i => g (bound - p - t + i)
    p := p
    hp := hp
    reach := (hmulti (bound - p - t) (by omega)).to_evstep
    traj := fun i hi => hsteps (bound - p - t + i) (by omega)
    matchSH := fun j hj => by
      obtain ⟨hst, hhd⟩ := sameStateHead_eq (htssh (t - j) (Nat.sub_le t j))
      rw [show bound - (t - j) = bound - p - t + (j + p) from by omega,
          show bound - p - (t - j) = bound - p - t + j from by omega] at hst hhd
      exact ⟨hst.symm, hhd.symm⟩
    base := by
      have hshift : LoopCert.shift (fun i => g (bound - p - t + i)) p
          = (g bound).pos - (g (bound - p)).pos := by
        have hd := hdisp (t - p) (Nat.sub_le t p)
        rwa [show bound - (t - p) = bound - p - t + 2 * p from by omega,
             show bound - p - (t - p) = bound - p - t + p from by omega] at hd
      rw [hshift, show bound - p - t + p = bound - t from by omega, Nat.add_zero]
      exact htbase
  }⟩

end Correctness

private theorem run_eq_true_nonHalting
    (bound : ℕ) (M : Machine l s)
    (h : run bound M = true) :
    ¬M.halts TM.Table.init := by
  obtain ⟨c⟩ := Correctness.loopCert_of_run h
  exact TM.Table.Machine.halts.skip_evstep c.reach c.nonHalting

def decider (bound : ℕ) (M : Machine l s) : HaltM M Unit :=
  if h : run bound M = true then
    .loops_prf (run_eq_true_nonHalting bound M h)
  else
    .unknown ()

end Deciders.Loop1
