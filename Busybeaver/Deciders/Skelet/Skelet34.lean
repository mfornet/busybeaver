import Busybeaver.Deciders.Skelet.EvStepTactics
import Busybeaver.TM.Table.Parse
import Busybeaver.Deciders.Skelet.ShiftOverflowBins
import Busybeaver.Deciders.Skelet.TapeCalc

/-!
## Skelet #34 (`sporadicMachine11`) development

A Lean port of `Coq-BB5/BusyCoq/Skelet34.v` (sligocki's Skelet #34 analysis).
Shares `FixedBin`, `ShiftOverflow`, and the general left-counter sweeps /
reset-closure machinery in `ShiftOverflowBins`.
-/
open Turing
open TM.Table
open Deciders.Skelet.ShiftOverflowBins
open Deciders.Skelet.ShiftOverflow
open Deciders.Skelet.FixedBin

namespace Deciders.Skelet.Skelet34

abbrev M : Machine 4 1 := mach["1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RA"]

local notation "𝟙" => (1 : Symbol 1)
local notation "𝟘" => (0 : Symbol 1)

-- Transitions (A=0, B=1, C=2, D=3, E=4).
lemma gA0 : M.get 0 0 = .next 1 .right 1 := rfl
lemma gA1 : M.get 0 1 = .next 1 .left 2 := rfl
lemma gB0 : M.get 1 0 = .next 0 .right 2 := rfl
lemma gB1 : M.get 1 1 = .next 0 .right 1 := rfl
lemma gC0 : M.get 2 0 = .next 1 .left 3 := rfl
lemma gC1 : M.get 2 1 = .next 0 .left 0 := rfl
lemma gD0 : M.get 3 0 = .next 1 .left 4 := rfl
lemma gE0 : M.get 4 0 = .next 1 .left 0 := rfl
lemma gE1 : M.get 4 1 = .next 1 .right 0 := rfl
-- blank-edge
lemma gA0d : M.get 0 default = .next 1 .right 1 := rfl
lemma gB0d : M.get 1 default = .next 0 .right 2 := rfl
lemma gC0d : M.get 2 default = .next 1 .left 3 := rfl
lemma gD0d : M.get 3 default = .next 1 .left 4 := rfl
lemma gE0d : M.get 4 default = .next 1 .left 0 := rfl

abbrev headR := ShiftOverflowBins.headR

open TM.Table (headL)

/-- The counter configuration `D n m` (Coq `D`): `L n <{{C}} [1;0;1;0] *> R m`. -/
def D (n : Num) (m : PosNum) : Config 4 1 :=
  headL 2 (L n) (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R m)))))

/-- The reset configuration `E n a m` (Coq `E`): `K n <{{C}} [1;0;1;a] *> R m`. -/
def E (n : Num) (a : Symbol 1) (m : PosNum) : Config 4 1 :=
  headL 2 (K n) (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m)))))

lemma L_inc_zero (r : side) : headL 2 (L 0) r -[M]->* headR 1 (L' .one) r :=
  L_inc_zero_of gA0 gB1 gC0 gD0 gE0 r

lemma headL_L' (k : PosNum) (R : side) :
    headL 2 (L' k) R = (⟨2, Tape.mk' (K' k) (ListBlank.cons (0 : Symbol 1) R)⟩ : Config 4 1) :=
  ShiftOverflowBins.headL_L' 2 k R

lemma L'_inc (p : PosNum) (r : side) : headL 2 (L' p) r -[M]->* headR 1 (L' (PosNum.succ p)) r :=
  L'_inc_of gA0 gA1 gB1 gC0 gD0 gE0 p r

lemma L_inc (n : Num) (r : side) : headL 2 (L n) r -[M]->* headR 1 (L (Num.succ n)) r :=
  L_inc_of gA0 gA1 gB1 gC0 gD0 gE0 n r

/-- Right counter increment with no overflow (Coq `R_inc_has0`). -/
lemma R_inc_has0 {n : PosNum} (h : Has0 n) (l : side) :
    headR 2 (ListBlank.cons 𝟘 l) (R n) -[M]->* headL 0 l (ListBlank.cons 𝟘 (R n.succ)) := by
  induction h generalizing l with
  | bit0 n =>
      show headR 2 (ListBlank.cons 𝟘 l) (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R n)))
        -[M]->* headL 0 l (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (R n))))
      evsteps step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_head gC1 _ _
  | @bit1 n h ih =>
      show headR 2 (ListBlank.cons 𝟘 l) (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (R n)))
        -[M]->* headL 0 l (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R n.succ))))
      evchain step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _
      refine (ih (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 l))).trans ?_
      rw [headL_cons]
      evsteps step_left_mk' gA1 _ _, step_left_head gC1 _ _

/-- One counter increment (Coq `D_inc`). -/
lemma D_inc {n : Num} {m : PosNum} (h : Has0 m) :
    D n m -[M]->* D (Num.succ n) m.succ := by
  unfold D
  refine (L_inc n _).trans ?_
  evchain step_right_mk' gB1 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _
  refine (R_inc_has0 h _).trans ?_
  rw [headL_cons]
  evsteps step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_left_head gA1 _ _

lemma D_run {n : Num} {m : PosNum} (u : ℕ) (hu : u ≤ b m) :
    D n m -[M]->* D ((u : Num) + n) (addN u m) :=
  D_run_of_inc D D_inc u hu

lemma D_finish {n : Num} {m : PosNum} :
    D n m -[M]->* D ((b m : Num) + n) (addN (b m) m) :=
  D_run (b m) le_rfl

/-- Right counter increment with overflow (Coq `R_inc_all1`). -/
lemma R_inc_all1 {n : PosNum} (h : All1 n) (l : side) :
    headR 2 (ListBlank.cons 𝟘 l) (R n) -[M]->* headL 2 l (R n.succ) := by
  induction h generalizing l with
  | one =>
      show headR 2 (ListBlank.cons 𝟘 l) (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 ∅))
        -[M]->* headL 2 l (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 ∅))))
      evsteps step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_blank gC0d _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_left_head gA1 _ _
  | @bit1 m hm ih =>
      show headR 2 (ListBlank.cons 𝟘 l) (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 (R m)))
        -[M]->* headL 2 l (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R m.succ)))
      evchain step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _
      refine (ih (ListBlank.cons 𝟙 (ListBlank.cons 𝟙 l))).trans ?_
      rw [headL_cons]
      evsteps step_left_mk' gC1 _ _, step_left_head gA1 _ _

/-- `start_reset` as a strict-progress step (Coq `start_reset'`). -/
lemma start_reset' (n : Num) {m : PosNum} (h : All1 m) :
    D n m -[M]->+ E (Num.succ n) 1 m.succ := by
  unfold D
  refine Trans.trans (L_inc n _) (?_ : _ -[M]->+ _)
  rw [L_as_K]
  refine Trans.trans (Machine.Progress.single (step_right_mk' gB1 _ _)) (?_ : _ -[M]->* _)
  evchain step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _
  refine (R_inc_all1 h _).trans ?_
  rw [headL_cons]
  evsteps step_left_mk' gC1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_left_head gA1 _ _

lemma start_reset (n : Num) {m : PosNum} (h : All1 m) :
    D n m -[M]->* E (Num.succ n) 1 m.succ :=
  (start_reset' n h).to_evstep

lemma eat_LI (l : side) (t : PosNum) :
    headL 2 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 l)))) (R t)
      -[M]->* headL 2 l (R t.bit1.bit1) :=
  eat_LI_of gA1 gC0 gD0 gE0 l t

/-- Coq `eat_KI`. -/
lemma eat_KI {t : PosNum} (h : Has0 t) (l : side) :
    headL 2 (ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 l)))) (R t)
      -[M]->* headL 2 l (R t.succ.bit0.bit0) := by
  rw [headL_cons]
  evchain step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _
  refine (R_inc_has0 h _).trans ?_
  rw [headL_cons]
  evsteps step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_left_head gA1 _ _

lemma Lk_inc {k : ℕ} {n n' : Bin k} (hn : Succ n n') (l r : side) :
    headL 2 ((Lk n : List (Symbol 1)) ++ l) r -[M]->* headR 1 ((Lk n' : List (Symbol 1)) ++ l) r :=
  Lk_inc_of gA0 gA1 gB1 gC0 gD0 gE0 hn l r

/-- Coq `LaR_inc`. -/
lemma LaR_inc {k : ℕ} (a : Symbol 1) {np ns : Bin k} (hn : Succ np ns) {m : PosNum} (hm : Has0 m)
    (l : side) :
    headL 2 ((Lk np : List (Symbol 1)) ++ l)
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m)))))
      -[M]->* headL 2 ((Lk ns : List (Symbol 1)) ++ l)
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m.succ))))) := by
  match a with
  | 0 =>
      refine (Lk_inc hn l _).trans ?_
      evchain step_right_mk' gB1 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _
      refine (R_inc_has0 hm _).trans ?_
      rw [headL_cons]
      evsteps step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_left_head gA1 _ _
  | 1 =>
      refine (Lk_inc hn l _).trans ?_
      evchain step_right_mk' gB1 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _
      refine (R_inc_has0 hm _).trans ?_
      rw [headL_cons]
      evsteps step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC1 _ _, step_right_mk' gA0 _ _, step_right_mk' gB0 _ _, step_left_mk' gC0 _ _, step_left_mk' gD0 _ _, step_right_mk' gE1 _ _, step_left_mk' gA1 _ _, step_left_mk' gC1 _ _, step_left_head gA1 _ _

lemma LaR_incs {k : ℕ} (a : Symbol 1) {u : ℕ} {np ns : Bin k} (hp : Plus u np ns) {m : PosNum}
    (hu : u ≤ b m) (l : side) :
    headL 2 ((Lk np : List (Symbol 1)) ++ l)
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m)))))
      -[M]->* headL 2 ((Lk ns : List (Symbol 1)) ++ l)
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R (addN u m)))))) :=
  LaR_incs_of_inc (F := fun b m => headL 2 ((Lk b : List (Symbol 1)) ++ l)
    (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m))))))
    (fun {_ _} s {_} hm => LaR_inc a s hm l) hp hu

lemma LaR_max {k : ℕ} (a : Symbol 1) {m : PosNum} (hm : 2 ^ k - 1 ≤ b m) (l : side) :
    headL 2 ((Lk (binMin k) : List (Symbol 1)) ++ l)
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m)))))
      -[M]->* headL 2 ((Lk (binMax k) : List (Symbol 1)) ++ l)
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R (addN (2 ^ k - 1) m)))))) :=
  LaR_incs a (inc_to_max k) hm l

lemma eat_bin_max (k : ℕ) {t : PosNum} (h : Has0 t) (l : side) :
    headL 2 ((Lk (binMax k) : List (Symbol 1)) ++
        ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 l)))) (R t)
      -[M]->* headL 2 l
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R (pow4 k t.succ)))))) :=
  eat_bin_max_of_eat
    (mid := fun l => ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 l))))
    (post := fun l x => headL 2 l (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R x))))))
    eat_LI (fun h l => eat_KI h l) k h l

lemma drop_KI {k : ℕ} (a : Symbol 1) {m : PosNum} (hm : 2 ^ k - 1 ≤ b m) (l : side) :
    headL 2 ((Lk (binMin k) : List (Symbol 1)) ++
        ListBlank.cons 𝟘 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 l))))
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons a (R m)))))
      -[M]->* headL 2 l
        (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (ListBlank.cons 𝟙 (ListBlank.cons 𝟘 (R (pow4 k (f m a k).succ)))))) :=
  (LaR_max a hm _).trans (R_f m a k ▸ eat_bin_max k (has0_f m a k) l)

lemma step_reset (n : Num) (m : PosNum) (a : Symbol 1) (hinv : (n : ℕ) ≤ b m) (hpos : 0 < (n : ℕ)) :
    ∃ (n' : Num) (m' : PosNum),
      (E n a m -[M]->* E n' 0 m') ∧ (n' : ℕ) < (n : ℕ) ∧ (n' : ℕ) ≤ b m' :=
  simple_step_reset_of (fun _ _ _ => rfl) (fun {_} a {_} hm l => drop_KI a hm l) n m a hinv hpos

lemma do_reset (n : Num) (m : PosNum) (a : Symbol 1) (hinv : (n : ℕ) ≤ b m) (hpos : 0 < (n : ℕ)) :
    ∃ m' : PosNum, E n a m -[M]->* E 0 0 m' :=
  simple_do_reset_of step_reset n m a hinv hpos

lemma D_next (m : PosNum) : ∃ m' : PosNum, D 0 m -[M]->+ D 0 m' :=
  simple_D_next_of D E (fun _ => rfl) D_finish start_reset' do_reset m

private def stepFn : Label 4 → Symbol 1 → Stmt 4 1
  | 0, 0 => .next 1 .right 1
  | 0, 1 => .next 1 .left 2
  | 1, 0 => .next 0 .right 2
  | 1, 1 => .next 0 .right 1
  | 2, 0 => .next 1 .left 3
  | 2, 1 => .next 0 .left 0
  | 3, 0 => .next 1 .left 4
  | 3, 1 => .halt
  | 4, 0 => .next 1 .left 0
  | 4, 1 => .next 1 .right 0

private lemma stepFn_eq : ∀ q a, stepFn q a = M.get q a := by decide

/-- `init` reaches `D 0 1441` (Coq `c0 -->* D 0 1441`). -/
lemma enters : init -[M]->* D 0 1441 := by
  have h1441 : (1441 : PosNum) =
      PosNum.one.bit0.bit1.bit1.bit0.bit1.bit0.bit0.bit0.bit0.bit1 :=
    posNum_eq_of_cast (by simp [PosNum.cast_bit0, PosNum.cast_bit1])
  rw [h1441]
  exact RawCfg.run_evstep_fn stepFn_eq 608 RawCfg.toConfig_init
    (d := ⟨2, 0, [], 1 :: 0 :: 1 :: 0 :: RList PosNum.one.bit0.bit1.bit1.bit0.bit1.bit0.bit0.bit0.bit0.bit1⟩)
    (by simp [RawCfg.toConfig, D, L, headL_empty, Tape.mk', ← mk_RList, ListBlank.cons_mk]; rfl)
    rfl

/-- Skelet #34 (`sporadicMachine11`) does not halt (Coq `nonhalt`). -/
theorem nonHalting : ¬ M.halts init := by
  have cs : ClosedSet M (fun C => ∃ m : PosNum, C = D 0 m) init :=
    ⟨by rintro ⟨C, m, rfl⟩; obtain ⟨m', hstep⟩ := D_next m; exact ⟨⟨D 0 m', m', rfl⟩, hstep⟩,
     ⟨⟨D 0 1441, 1441, rfl⟩, enters⟩⟩
  exact cs.nonHalting

end Deciders.Skelet.Skelet34
