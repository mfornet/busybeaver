-- TODO: Rename everything that says Table for Tabular
import Busybeaver.Basic

namespace TM.Table

section Defs
inductive Stmt (l s: ℕ)
| halt
| next: Symbol s → Turing.Dir → Label l → Stmt l s
deriving DecidableEq

instance: Inhabited $ Stmt l s := ⟨.halt⟩

-- Machines are arrays of code (label-major)
structure Machine (l s: ℕ) where
  vals: Array <| Stmt l s
  wf: vals.size = (l + 1) * (s + 1)

def Machine.get_index (M: Machine l s) (lab: Label l) (sym: Symbol s): Fin M.vals.size :=
  ⟨lab.val * (s + 1) + sym.val, M.wf ▸
    calc lab.val * (s + 1) + sym.val
      _ ≤ l * (s + 1) + sym.val := Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ lab.isLt)) _
      _ < l * (s + 1) + (s + 1) := Nat.add_lt_add_left sym.isLt _
      _ = (l + 1) * (s + 1) := (Nat.succ_mul l (s + 1)).symm⟩

@[simp]
lemma Machine.get_index.size_only {M M': Machine l s} {lab: Label l} {sym: Symbol s}:
  (M.get_index lab sym).val = (M'.get_index lab sym).val := rfl

@[simp]
lemma Machine.get_index.embed {M: Machine l s} {lab lab': Label l} {sym sym': Symbol s}:
    (M.get_index lab sym = M.get_index lab' sym') ↔ (lab = lab' ∧ sym = sym') := by
  refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have hval : lab.val * (s + 1) + sym.val = lab'.val * (s + 1) + sym'.val := congrArg Fin.val heq
  have hsym : sym = sym' := Fin.ext <| by
    have := congrArg (· % (s + 1)) hval
    rwa [Nat.mul_add_mod_of_lt sym.isLt, Nat.mul_add_mod_of_lt sym'.isLt] at this
  subst hsym
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ s) (Nat.add_right_cancel hval)), rfl⟩

@[simp]
lemma Machine.get_index.size_only_embed {M M': Machine l s} {lab lab': Label l} {sym sym': Symbol s}:
    ((M.get_index lab sym).val = (M'.get_index lab' sym').val) ↔ (lab = lab' ∧ sym = sym') := by
  rw [Machine.get_index.size_only (M':=M) (M:=M') (lab:=lab') (sym:=sym'),
    ← Machine.get_index.embed (M:=M)]
  exact Fin.val_inj

def Machine.get_lab_sym (M: Machine l s) (idx: Fin M.vals.size): Label l × Symbol s :=
  (⟨idx.val / (s + 1), (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ s)).mpr (M.wf ▸ idx.isLt)⟩,
   ⟨idx.val % (s + 1), Nat.mod_lt _ (Nat.zero_lt_succ s)⟩)

@[simp]
lemma Machine.get_lab_sym.size_only {M M': Machine l s} {idx: Fin M.vals.size}:
  M.get_lab_sym idx = M'.get_lab_sym ⟨idx.val, M'.wf.symm ▸ M.wf ▸ idx.isLt⟩ := rfl

@[simp]
lemma Machine.get_lab_sym_get_index {M: Machine l s} {lab: Label l} {sym: Symbol s}:
    (M.get_lab_sym <| M.get_index lab sym) = (lab, sym) :=
  Prod.ext
    (Fin.ext (by
      change (lab.val * (s + 1) + sym.val) / (s + 1) = lab.val
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_succ s), Nat.div_eq_of_lt sym.isLt, Nat.zero_add]))
    (Fin.ext (Nat.mul_add_mod_of_lt sym.isLt))

@[simp, grind .]
lemma Machine.get_index_get_lab_sym {M: Machine l s} {idx: Fin M.vals.size}:
    let (lab, sym) := M.get_lab_sym idx
    M.get_index lab sym = idx :=
  Fin.ext (Nat.div_add_mod' idx.val (s + 1))

def Machine.get (M: Machine l s) (lab: Label l) (sym: Symbol s): Stmt l s :=
  M.vals[M.get_index lab sym]

def Machine.map (M: Machine l s) (f: Fin M.vals.size → Stmt l s → Stmt l s): Machine l s :=
  { vals := M.vals.mapFinIdx (fun i a hi ↦ f ⟨i, hi⟩ a),
    wf := Array.size_mapFinIdx.trans M.wf }

@[simp]
lemma Machine.map_get {M: Machine l s} {f: Fin M.vals.size → Stmt l s → Stmt l s} {lab: Label l} {sym: Symbol s}:
  (M.map f).get lab sym = f (M.get_index lab sym) (M.get lab sym) := by simp [Machine.map, Machine.get, Machine.get_index]

def Machine.map' (M: Machine l s) (f: Label l → Symbol s → Stmt l s → Stmt l s): Machine l s :=
  M.map <| λ idx ↦
    let (lab, sym) := M.get_lab_sym idx
    f lab sym

@[simp]
lemma Machine.map'_get {M: Machine l s} {f: Label l → Symbol s → Stmt l s → Stmt l s} {lab: Label l} {sym: Symbol s}:
  (M.map' f).get lab sym = f lab sym (M.get lab sym) := by simp [Machine.map']

def Machine.update_with (M: Machine l s) (lab: Label l) (sym: Symbol s) (S: Stmt l s) : Machine l s := {
  vals := M.vals.set (M.get_index lab sym) S,
  wf := by simp [M.wf]
}

@[simp]
lemma Machine.update_with.get {M: Machine l s} {lab lab': Label l} {sym sym': Symbol s} {S: Stmt l s}:
    (M.update_with lab sym S).get lab' sym' = if lab = lab' ∧ sym = sym' then S else M.get lab' sym' := by
  simp only [Machine.update_with, Machine.get, Fin.getElem_fin, Array.getElem_set,
    Machine.get_index.size_only_embed]
  rfl

@[simp]
lemma Machine.update_with.get_eq {M: Machine l s} {lab: Label l} {sym: Symbol s} {S: Stmt l s} :
  (M.update_with lab sym S).get lab sym = S := by simp [Machine.update_with.get]

structure Config (l s : ℕ) where
  state : Label l
  tape : Turing.Tape (Symbol s)

end Defs

instance : DecidableEq (Config l s) :=
  -- NB: tactic-free so that `decide` can kernel-reduce this instance.
  fun a b =>
    decidable_of_iff (a.state = b.state ∧ a.tape = b.tape)
      (by cases a; cases b; simp)

variable {l s: ℕ }

section PrettyPrint
open Std.Format Lean

unsafe instance: Repr (Config l s) := ⟨λ cfg _ ↦
  let leftRepr := Quot.unquot cfg.tape.left |>.reverse.map repr
  let rightRepr := Quot.unquot cfg.tape.right |>.map repr
  Std.Format.joinSep leftRepr " " ++ s!" {cfg.state}>{cfg.tape.head} " ++ Std.Format.joinSep
  rightRepr " "⟩

instance: Repr (Stmt l s) where
  reprPrec := λ s _ ↦ match s with
    | .halt => "---"
    | .next s d l => repr s ++ repr d ++ toString (Char.ofNat (l + Char.toNat 'A'))

instance: Repr (Machine l s) := ⟨λ M _ ↦
  joinSep (Finset.univ (α:=Label l) |>.sort (· ≤ ·) |>.map (λ lab ↦
    join (Finset.univ (α:=Symbol s) |>.sort (· ≤ ·) |>.map (λ sym ↦ repr $ M.get lab sym))
  )) "_"⟩

end PrettyPrint

instance Machine.inhabited: Inhabited $ Machine l s := ⟨{
  vals := Array.replicate ((l + 1) * (s + 1)) .halt,
  wf := Array.size_replicate
}⟩

@[simp]
lemma Machine.default_all_halt {l s: ℕ} {lab : Label l} {sym : Symbol s}:
  (default: Machine l s).get lab sym = .halt := by simp [default, Machine.get]

instance : TM.Model (Machine l s) where
  State := Label l
  Symbol := Symbol s
  instDecEqState := inferInstance
  instDecEqSymbol := inferInstance
  instBlankSymbol := inferInstance
  instInitialState := inferInstance
  stmt M orig := match M.get orig.state orig.tape.head with
    | .halt => (0, .halt)
    | .next sym dir state => (1, .next sym dir state)
  stmt_eq_of_state_head_eq M A B hstate hhead := by
    rw [hstate, hhead]
  step M orig :=
    match M.get orig.state orig.tape.head with
    | .halt => ⟨0, .halted orig⟩
    | .next sym dir state =>
        ⟨1, .continue { state, tape := orig.tape.write sym |>.move dir }⟩
  step_stmt M C := by
    cases M.get C.state C.tape.head <;> rfl
  step_zero_iff M C := by
    cases h : M.get C.state C.tape.head <;> simp

instance Stmt.fintype: Fintype $ Stmt l s :=
  Fintype.ofEquiv (Option (Symbol s × Turing.Dir × Label l)) {
    toFun := fun | .none => .halt | .some (s, d, l) => .next s d l
    invFun := fun | .halt => .none | .next s d l => .some (s, d, l)
    left_inv := fun v => by cases v <;> rfl
    right_inv := fun v => by cases v <;> rfl
  }

instance Machine.finite: Fintype $ Machine l s :=
  let n := (l + 1) * (s + 1)
  Fintype.ofEquiv (Fin n → Stmt l s) {
    toFun := fun f => ⟨Array.ofFn f, Array.size_ofFn⟩
    invFun := fun M i => M.vals[i.val]'(M.wf.symm ▸ i.isLt)
    left_inv := fun f => funext fun i => by simp
    right_inv := fun ⟨vals, wf⟩ => by
      simp only [Machine.mk.injEq]
      exact Array.ext (Array.size_ofFn.trans wf.symm) fun i _ _ => by simp
  }

instance Machine.decEq: DecidableEq (Machine l s) :=
  -- NB: tactic-free so that `decide` can kernel-reduce this instance.
  fun A B =>
    decidable_of_iff (A.vals = B.vals)
      (by cases A; cases B; simp)

@[ext]
lemma Machine.ext {M M': Machine l s} (h : ∀ lab sym, M.get lab sym = M'.get lab sym) : M = M' := by
  cases M with | mk C hC =>
  cases M' with | mk C' hC' =>
  congr 1
  refine Array.ext (hC.trans hC'.symm) fun i hi hi' => ?_
  let ls := (Machine.mk C hC).get_lab_sym ⟨i, hi⟩
  have hEq := h ls.1 ls.2
  have h1 : (Machine.mk C hC).get_index ls.1 ls.2 = ⟨i, hi⟩ :=
    Machine.get_index_get_lab_sym (M := ⟨C, hC⟩) (idx := ⟨i, hi⟩)
  have h2 : (Machine.mk C' hC').get_index ls.1 ls.2 = ⟨i, hi'⟩ :=
    Fin.ext (show ((Machine.mk C hC).get_index ls.1 ls.2).val = i from congrArg Fin.val h1)
  simpa only [Machine.get, h1, h2, Fin.getElem_fin] using hEq

instance Config.inhabited : Inhabited (Config l s) := ⟨⟨default, default⟩⟩

-- TODO: Remove this in favor TM.Model.step
def Machine.step (M : Machine l s) (orig : Config l s) : Option (Config l s) :=
  match M.get orig.state orig.tape.head with
  | .halt => none
  | .next sym dir state => some { state, tape := orig.tape.write sym |>.move dir }

def Machine.eval (M : Machine l s) (bound : ℕ) (orig : Config l s) : Option (Config l s) :=
  match bound with
  | 0 => orig
  | n + 1 => M.step orig >>= M.eval n

def Machine.LastState (M : Machine l s) (σ : Config l s) : Bool := M.step σ |>.isNone

def init : Config l s := default

@[simp] lemma init_state : (init : Config l s).state = default := rfl

@[simp] lemma init_tape : (init : Config l s).tape = default := rfl

lemma Machine.step_eq_model_step (M : Machine l s) (orig : Config l s) :
    M.step orig =
      match TM.Model.step M ⟨orig.state, orig.tape⟩ with
      | ⟨_, .continue cfg⟩ => some ⟨cfg.state, cfg.tape⟩
      | ⟨_, .halted _⟩ => none := by
  cases h : M.get orig.state orig.tape.head <;> simp [Machine.step, TM.Model.step, h]

end TM.Table
