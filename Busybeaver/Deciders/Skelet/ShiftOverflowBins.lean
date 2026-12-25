import Busybeaver.Deciders.Sweep
import Busybeaver.Deciders.Skelet.EvStepTactics
import Busybeaver.Deciders.Skelet.FixedBin
import Busybeaver.Deciders.Skelet.ShiftOverflow
import Busybeaver.Deciders.Skelet.TapeCalc
import Busybeaver.TM.Table.ClosedSet

/-!
# Tape-side encodings for the shift-overflow machines

A Lean port of `Coq-BB5/BusyCoq/ShiftOverflowBins.v`: the left/right tape-side
representations `L`/`R`/`K`/`Lk` of the binary counters used by the BB(5)
holdouts SM9–12 (Skelet #26/#33/#34/#35).  This is the third shared layer (after
`FixedBin` and `ShiftOverflow`) and the bridge from the abstract counter values
to the concrete tape (`Turing.ListBlank`).

Coq's `side` (a `Stream`) is Lean's `Turing.ListBlank (Symbol 1)`, head-nearest
first; `const 0` is `∅`.  The block-prepend operators `_ <* _` / `_ *> _` become
explicit `ListBlank.cons` chains, and the Coq reversed-list literal `<[…]` is
folded into that order.  The left counter ranges over `Num` (Coq `N`), the right
counter over `PosNum` (Coq `positive`).
-/

namespace Deciders.Skelet.ShiftOverflowBins

open Turing
open Deciders.Skelet.FixedBin (Bin)

/-- A one-sided tape (Coq `side`). -/
abbrev side := ListBlank (Symbol 1)

local notation "𝟙" => (1 : Symbol 1)
local notation "𝟘" => (0 : Symbol 1)

@[simp] lemma cons0_empty : ListBlank.cons (0 : Symbol 1) ∅ = ∅ := ListBlank.cons_default_empty

/-- Left counter body on a `positive` (Coq `L'`). -/
def L' : PosNum → side
  | .one => .cons 𝟘 (.cons 𝟘 (.cons 𝟘 (.cons 𝟙 ∅)))
  | .bit0 n => .cons 𝟘 (.cons 𝟘 (.cons 𝟘 (.cons 𝟘 (L' n))))
  | .bit1 n => .cons 𝟘 (.cons 𝟘 (.cons 𝟘 (.cons 𝟙 (L' n))))

/-- Left counter (Coq `L`). -/
def L : Num → side
  | .zero => ∅
  | .pos n => L' n

/-- Right counter (Coq `R`): each bit is a `[1;0]`/`[1;1]` pair, LSB nearest the head. -/
def R : PosNum → side
  | .one => .cons 𝟙 (.cons 𝟙 ∅)
  | .bit0 n => .cons 𝟙 (.cons 𝟘 (R n))
  | .bit1 n => .cons 𝟙 (.cons 𝟙 (R n))

/-- Left counter body in `K` form (Coq `K'`): `L'` with its head `0` dropped. -/
def K' : PosNum → side
  | .one => .cons 𝟘 (.cons 𝟘 (.cons 𝟙 ∅))
  | .bit0 n => .cons 𝟘 (.cons 𝟘 (.cons 𝟘 (.cons 𝟘 (K' n))))
  | .bit1 n => .cons 𝟘 (.cons 𝟘 (.cons 𝟙 (.cons 𝟘 (K' n))))

/-- `K` counter (Coq `K`). -/
def K : Num → side
  | .zero => ∅
  | .pos n => K' n

/-- Fixed-width left block (Coq `Lk`), as a finite list prepended onto a side. -/
def Lk : ∀ {k : ℕ}, Bin k → List (Symbol 1)
  | _, .bb => []
  | _, .b0 n => 𝟘 :: 𝟘 :: 𝟘 :: 𝟘 :: Lk n
  | _, .b1 n => 𝟘 :: 𝟘 :: 𝟘 :: 𝟙 :: Lk n

/-- `L'` is `K'` with a `0` pushed on (Coq `L_as_K`, positive part). -/
theorem L'_as_K' : ∀ n, L' n = ListBlank.cons 𝟘 (K' n)
  | .one => rfl
  | .bit0 n => by simp only [L', K', L'_as_K' n]
  | .bit1 n => by simp only [L', K', L'_as_K' n]

/-- `L n = K n` with a `0` pushed on (Coq `L_as_K`). -/
theorem L_as_K : ∀ n, L n = ListBlank.cons 𝟘 (K n)
  | .zero => by simp [L, K]
  | .pos n => L'_as_K' n

/-- Raw list form of `R` for quotient-free concrete stepping. -/
def RList : PosNum → List (Symbol 1)
  | .one => [𝟙, 𝟙]
  | .bit0 n => 𝟙 :: 𝟘 :: RList n
  | .bit1 n => 𝟙 :: 𝟙 :: RList n

lemma mk_RList : ∀ n, ListBlank.mk (RList n) = R n
  | .one => rfl
  | .bit0 n => by change ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.mk (RList n))) = _; rw [mk_RList]; rfl
  | .bit1 n => by change ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.mk (RList n))) = _; rw [mk_RList]; rfl

/-- Raw list form of `K'` for quotient-free concrete stepping. -/
def K'List : PosNum → List (Symbol 1)
  | .one => [𝟘, 𝟘, 𝟙]
  | .bit0 n => 𝟘 :: 𝟘 :: 𝟘 :: 𝟘 :: K'List n
  | .bit1 n => 𝟘 :: 𝟘 :: 𝟙 :: 𝟘 :: K'List n

lemma mk_K'List : ∀ n, ListBlank.mk (K'List n) = K' n
  | .one => rfl
  | .bit0 n => by
      change ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.mk (K'List n))))) = _
      rw [mk_K'List]; rfl
  | .bit1 n => by
      change ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.mk (K'List n))))) = _
      rw [mk_K'List]; rfl

/-! ## Shared combinators (`f`, `f1`, `R_f`, `prepare_K`) and general counter rules -/

open TM.Table Deciders.Skelet.ShiftOverflow Deciders.Skelet.FixedBin

/-- Rightward directed configuration (Coq `l {{q}}> r`). -/
def headR (q : Label 4) (L R : side) : Config 4 1 := ⟨q, Tape.mk' L R⟩

/-- `headL` over a positive left-counter body `L' k` in explicit `Tape.mk'` form. -/
lemma headL_L' (q : Label 4) (k : PosNum) (R : side) :
    headL q (L' k) R
      = (⟨q, Tape.mk' (K' k) (ListBlank.cons (0 : Symbol 1) R)⟩ : Config 4 1) := by
  rw [L'_as_K']; simp [headL_cons]

/-- Coq `f`: right-counter encoding after `2^k - 1` increments plus separator bit `a`. -/
def f (m : PosNum) (a : Symbol 1) (k : ℕ) : PosNum :=
  if a = 0 then (addN (2 ^ k - 1) m).bit0.bit0 else (addN (2 ^ k - 1) m).bit1.bit0

/-- Coq `f1`. -/
def f1 (m : PosNum) (a : Symbol 1) (k : ℕ) : PosNum :=
  if a = 0 then (addN (2 ^ k - 1) m).bit0 else (addN (2 ^ k - 1) m).bit1

/-- Coq `f_as_f1`. -/
lemma f_as_f1 (m : PosNum) (a : Symbol 1) (k : ℕ) : f m a k = (f1 m a k).bit0 := by
  unfold f f1; split <;> rfl

/-- Coq `has0_f`. -/
lemma has0_f (m : PosNum) (a : Symbol 1) (k : ℕ) : Has0 (f m a k) := by
  unfold f; split <;> exact Has0.bit0 _

/-- Coq `f_lt`. -/
lemma f_lt (m : PosNum) (a : Symbol 1) (k : ℕ) :
    ∃ x : PosNum, ((f m a k).succ : ℕ) = 4 * ((addN (2 ^ k - 1) m : PosNum) : ℕ) + (x : ℕ) ∧ (x : ℕ) ≤ 3 := by
  unfold f
  split
  · refine ⟨1, ?_, by simp⟩
    simp only [PosNum.cast_succ, PosNum.cast_bit0, PosNum.cast_one]; omega
  · refine ⟨3, ?_, le_rfl⟩
    have h3 : ((3 : PosNum) : ℕ) = 3 := rfl
    simp only [PosNum.cast_succ, PosNum.cast_bit0, PosNum.cast_bit1, h3]; omega

/-- Reinterpret the `1 0 1 a` prefix over `R (addN (2^k-1) m)` as `R (f m a k)`. -/
lemma R_f (m : PosNum) (a : Symbol 1) (k : ℕ) :
    ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R (addN (2 ^ k - 1) m)))))
      = R (f m a k) := by
  match a with
  | 0 => rfl
  | 1 => rfl

/-- Coq `prepare_K`: decompose any positive `n` into its trailing `k` zero bits
(`Lk (binMin k)`) followed by a `K`-marker and quotient `n'`. -/
lemma prepare_K (n : Num) (hn : 0 < (n : ℕ)) : ∃ (k : ℕ) (n' : Num),
    K n = (Lk (binMin k) : List (Symbol 1)) ++
        ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (K n'))))
      ∧ (n : ℕ) = 2 ^ k + 2 ^ (k + 1) * (n' : ℕ) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | pos p =>
    clear hn
    induction p using PosNum.recOn with
    | one => exact ⟨0, 0, by simp [K, K', binMin, Lk], rfl⟩
    | bit1 p _ => exact ⟨0, .pos p, rfl, by simp only [Num.cast_pos, PosNum.cast_bit1]; omega⟩
    | bit0 p ih =>
      obtain ⟨k, n', hk, hn'⟩ := ih
      refine ⟨k + 1, n', ?_, ?_⟩
      · simp only [K, K', binMin, Lk, ListBlank.append_cons] at hk ⊢; rw [hk]
      · simp only [Num.cast_pos, PosNum.cast_bit0, pow_succ', mul_assoc] at hn' ⊢; omega

/-! ### General left-counter sweeps for the SM10/11/12 (`Skelet33`/`34`/`35`) family -/

section SharedLeftSweeps

variable {M : Machine 4 1}
  (gA0 : M.get 0 0 = .next 1 .right 1)
  (gA1 : M.get 0 1 = .next 1 .left 2)
  (gB1 : M.get 1 1 = .next 0 .right 1)
  (gC0 : M.get 2 0 = .next 1 .left 3)
  (gD0 : M.get 3 0 = .next 1 .left 4)
  (gE0 : M.get 4 0 = .next 1 .left 0)

include gA0 gA1 gB1 gC0 gD0 gE0

omit gA1 in
lemma L_inc_zero_of (r : side) :
    headL 2 (L 0) r -[M]->* headR 1 (L' .one) r := by
  rw [show (L 0) = (∅ : side) from rfl, headL_empty]
  simp only [L', headR]
  evsteps step_left_edge gC0 r, step_left_edge gD0 _, step_left_edge gE0 _,
    step_right_mk' gA0 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _

lemma L'_inc_of (p : PosNum) (r : side) :
    headL 2 (L' p) r -[M]->* headR 1 (L' (PosNum.succ p)) r := by
  induction p using PosNum.recOn generalizing r with
  | one =>
      simp only [L', headR, headL_cons, PosNum.succ]
      evchain step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_left_mk' gE0 _ _, step_left_edge gA1 _
      refine Machine.EvStep.trans (L_inc_zero_of gA0 gB1 gC0 gD0 gE0 _) ?_
      simp only [L', headR]
      evsteps step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _
  | bit1 k ih =>
      simp only [L', headR, headL_cons, PosNum.succ]
      evchain step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_left_mk' gE0 _ _
      rw [L'_as_K']
      evchain step_left_mk' gA1 _ _
      have key := ih (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 r))))
      rw [headL_L'] at key
      refine Machine.EvStep.trans key ?_
      simp only [headR]
      evsteps step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _
  | bit0 k _ =>
      simp only [L', headR, headL_cons, PosNum.succ]
      evsteps step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_left_mk' gE0 _ _,
        step_right_mk' gA0 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _

lemma L_inc_of (n : Num) (r : side) :
    headL 2 (L n) r -[M]->* headR 1 (L (Num.succ n)) r := by
  cases n with
  | zero => exact L_inc_zero_of gA0 gB1 gC0 gD0 gE0 r
  | pos p => exact L'_inc_of gA0 gA1 gB1 gC0 gD0 gE0 p r

lemma Lk_inc_of {k : ℕ} {n n' : Bin k} (hn : Succ n n') (l r : side) :
    headL 2 ((Lk n : List (Symbol 1)) ++ l) r -[M]->* headR 1 ((Lk n' : List (Symbol 1)) ++ l) r := by
  induction hn generalizing l r with
  | b0 n =>
      simp only [Lk, ListBlank.append_cons]; rw [headL_cons]
      evsteps step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_left_mk' gE0 _ _,
        step_right_mk' gA0 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _
  | @b1 _ _ _ _ ih =>
      simp only [Lk, ListBlank.append_cons]; rw [headL_cons]
      evchain step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_left_mk' gE0 _ _, step_left_head gA1 _ _
      refine (ih l (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 r))))).trans ?_
      evsteps step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _, step_right_mk' gB1 _ _

omit gA0 gB1 in
lemma eat_LI_of (l : side) (t : PosNum) :
    headL 2 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 l)))) (R t)
      -[M]->* headL 2 l (R t.bit1.bit1) := by
  rw [headL_cons]
  evsteps step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_left_mk' gE0 _ _, step_left_head gA1 _ _

end SharedLeftSweeps

/-! ### General counter iteration & simple-reset closure rules -/

/-- General iterated counter increment (`D_run`) from any single-step `D_inc`. -/
lemma D_run_of_inc {M : Machine 4 1} {D : Num → PosNum → Config 4 1}
    (hinc : ∀ {n : Num} {m : PosNum}, Has0 m → D n m -[M]->* D (Num.succ n) m.succ)
    {n : Num} {m : PosNum} (u : ℕ) (hu : u ≤ b m) :
    D n m -[M]->* D ((u : Num) + n) (addN u m) := by
  induction u generalizing n m with
  | zero => simpa using Machine.EvStep.refl
  | succ u ih =>
      have hbm : 0 < b m := by omega
      have hstep := (hinc (n := n) (bgt0_has0 hbm)).trans
        (ih (n := Num.succ n) (m := m.succ) (by rw [b_succ hbm]; omega))
      have hnum : (u : Num) + Num.succ n = ((u + 1 : ℕ) : Num) + n :=
        Num.to_nat_inj.mp (by simp [Num.cast_succ]; omega)
      have hadd : addN u m.succ = addN (u + 1) m :=
        (Function.iterate_succ_apply PosNum.succ u m).symm
      rwa [hnum, hadd] at hstep

/-- General iterated fixed-bin increment (`LaR_incs`) from any single-step `LaR_inc`. -/
lemma LaR_incs_of_inc {M : Machine 4 1} {k : ℕ} {F : Bin k → PosNum → Config 4 1}
    (hinc : ∀ {np ns : Bin k}, Succ np ns → ∀ {m : PosNum}, Has0 m → F np m -[M]->* F ns m.succ)
    {u : ℕ} {np ns : Bin k} (hp : Plus u np ns) {m : PosNum} (hu : u ≤ b m) :
    F np m -[M]->* F ns (addN u m) := by
  induction hp generalizing m with
  | zero _ => simpa using Machine.EvStep.refl
  | @succ ucount _ _ _ s _ ih =>
      have hbm : 0 < b m := by omega
      refine (hinc s (bgt0_has0 hbm)).trans ?_
      have hbound : ucount ≤ b m.succ := by rw [b_succ hbm]; omega
      rw [show addN (ucount + 1) m = addN ucount m.succ from Function.iterate_succ_apply PosNum.succ ucount m]
      exact ih hbound

/-- General `eat_bin_max` induction from `eat_LI` and a base `eat_base`. -/
lemma eat_bin_max_of_eat {M : Machine 4 1} {q : Label 4} {mid : side → side}
    {post : side → PosNum → Config 4 1}
    (heatLI : ∀ (l : side) (t : PosNum),
      headL q (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 l)))) (R t)
        -[M]->* headL q l (R t.bit1.bit1))
    (hbase : ∀ {t : PosNum}, Has0 t → ∀ l : side,
      headL q (mid l) (R t) -[M]->* post l t.succ)
    (k : ℕ) {t : PosNum} (h : Has0 t) (l : side) :
    headL q ((Lk (binMax k) : List (Symbol 1)) ++ mid l) (R t)
      -[M]->* post l (pow4 k t.succ) := by
  induction k generalizing t with
  | zero => simp only [binMax, Lk, ListBlank.append_empty]; exact hbase h l
  | succ k ih =>
      simp only [binMax, Lk, ListBlank.append_cons]
      exact (heatLI _ t).trans (ih (Has0.bit1 (Has0.bit1 h)))

/-- General `step_reset` for simple single-E-sweep machines (`Skelet34`, `Skelet35`). -/
lemma simple_step_reset_of {M : Machine 4 1}
    {E : Num → Symbol 1 → PosNum → Config 4 1}
    (hE : ∀ n a m, E n a m =
      headL 2 (K n) (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m))))))
    (hdrop : ∀ {k : ℕ} (a : Symbol 1) {m : PosNum}, 2 ^ k - 1 ≤ b m → ∀ l : side,
      headL 2 ((Lk (binMin k) : List (Symbol 1)) ++
          ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 l))))
          (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m)))))
        -[M]->* headL 2 l
          (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R (pow4 k (f m a k).succ)))))))
    (n : Num) (m : PosNum) (a : Symbol 1) (hinv : (n : ℕ) ≤ b m) (hpos : 0 < (n : ℕ)) :
    ∃ (n' : Num) (m' : PosNum),
      (E n a m -[M]->* E n' 0 m') ∧ (n' : ℕ) < (n : ℕ) ∧ (n' : ℕ) ≤ b m' := by
  obtain ⟨k, n', hK, hn⟩ := prepare_K n hpos
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmul : (n' : ℕ) ≤ 2 ^ (k + 1) * (n' : ℕ) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  refine ⟨n', pow4 k (f m a k).succ, ?_, by omega, ?_⟩
  · rw [hE, hE, hK]; exact hdrop a (by omega) (K n')
  · have hbt : b (addN (2 ^ k - 1) m) = b m - (2 ^ k - 1) := b_add _ (by omega)
    have hbf1 : 2 * b (addN (2 ^ k - 1) m) ≤ b (f1 m a k) := by
      unfold f1; split_ifs <;> simp [b]
    have hfsucc : b (f m a k).succ = 2 * b (f1 m a k) := by rw [f_as_f1]; rfl
    have hbm' : 2 * b (f1 m a k) ≤ b (pow4 k (f m a k).succ) := by
      rw [b_pow4, hfsucc]
      have := Nat.mul_le_mul_right (2 * b (f1 m a k) + 1) (Nat.one_le_two_pow (n := 2 * k))
      omega
    omega

/-- General `do_reset` from `step_reset`. -/
lemma simple_do_reset_of {M : Machine 4 1}
    {E : Num → Symbol 1 → PosNum → Config 4 1}
    (hstep : ∀ (n : Num) (m : PosNum) (a : Symbol 1), (n : ℕ) ≤ b m → 0 < (n : ℕ) →
      ∃ (n' : Num) (m' : PosNum),
        (E n a m -[M]->* E n' 0 m') ∧ (n' : ℕ) < (n : ℕ) ∧ (n' : ℕ) ≤ b m')
    (n : Num) (m : PosNum) (a : Symbol 1) (hinv : (n : ℕ) ≤ b m) (hpos : 0 < (n : ℕ)) :
    ∃ m' : PosNum, E n a m -[M]->* E 0 0 m' := by
  obtain ⟨n', m', h₁, -, h₃⟩ := hstep n m a hinv hpos
  induction hn : (n' : ℕ) using Nat.strong_induction_on generalizing n' m' with
  | _ k ih =>
      cases n' with
      | zero => exact ⟨m', h₁⟩
      | pos p =>
          have hp : 0 < ((Num.pos p : Num) : ℕ) := by simp [PosNum.cast_pos]
          obtain ⟨n'', m'', h₅, h₆, h₇⟩ := hstep (Num.pos p) m' 0 h₃ hp
          exact ih (n'' : ℕ) (by omega) n'' m'' (h₁.trans h₅) h₇ rfl

/-- General `D_next` for simple single-E-sweep machines (`Skelet34`, `Skelet35`). -/
lemma simple_D_next_of {M : Machine 4 1}
    (D : Num → PosNum → Config 4 1)
    (E : Num → Symbol 1 → PosNum → Config 4 1)
    (hDE : ∀ m, E 0 0 m = D 0 m)
    (hfinish : ∀ {n : Num} {m : PosNum}, D n m -[M]->* D ((b m : Num) + n) (addN (b m) m))
    (hstart : ∀ (n : Num) {m : PosNum}, All1 m → D n m -[M]->+ E (Num.succ n) 1 m.succ)
    (hdo : ∀ (n : Num) (m : PosNum) (a : Symbol 1), (n : ℕ) ≤ b m → 0 < (n : ℕ) →
      ∃ m' : PosNum, E n a m -[M]->* E 0 0 m')
    (m : PosNum) : ∃ m' : PosNum, D 0 m -[M]->+ D 0 m' := by
  let m'' := (addN (b m) m).succ
  have hsucc : b m'' = ((addN (b m) m : PosNum) : ℕ) := b0_succ (b_add_self m)
  have hle : ((Num.succ (b m : Num) : Num) : ℕ) ≤ b m'' := by
    rw [hsucc, addN_cast]
    have : 1 ≤ (m : ℕ) := m.one_le_cast
    simp [Num.cast_succ]
  have hpos : 0 < ((Num.succ (b m : Num) : Num) : ℕ) := by simp [Num.cast_succ]
  obtain ⟨m', hsteps⟩ := hdo (Num.succ (b m : Num)) m'' 1 hle hpos
  rw [hDE m'] at hsteps
  have finishStep : D 0 m -[M]->* D (b m : Num) (addN (b m) m) := by
    simpa using hfinish (n := 0) (m := m)
  exact ⟨m', Trans.trans (Trans.trans finishStep (hstart _ (b0_all1 (b_add_self m)))) hsteps⟩

end Deciders.Skelet.ShiftOverflowBins
