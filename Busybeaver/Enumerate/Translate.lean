/-
A translation is a swap of symbols on the tape.

We prove here that translated machine are equivalent to their original (through transformations)
-/
import Busybeaver.TM.Table
import Busybeaver.Enumerate.Basic

open TM.Table TM.Table.Machine

namespace Turing.Tape
/-
We begin by defining translations on tapes
-/

def translator (S S': Symbol s) (hS: default ≠ S) (hS': default ≠ S'): Turing.PointedMap (Symbol s) (Symbol s) := {
  f := swap S S',
  map_pt' := swap.ne hS hS'
}

def translate (T: Turing.Tape (Symbol s)) (S S': Symbol s) (hS: default ≠ S) (hS': default ≠ S'): Turing.Tape (Symbol s) :=
  T.map (translator S S' hS hS')


lemma ext [Inhabited α] {T₁ T₂: Turing.Tape α} (h: ∀(i: ℤ), T₁.nth i = T₂.nth i): T₁ = T₂ := by
  cases T₁; cases T₂; congr 1
  · exact h 0
  · exact Turing.ListBlank.ext fun i => h (.negSucc i)
  · exact Turing.ListBlank.ext fun i => h (.ofNat (i + 1))

@[simp]
lemma map_nth {Γ Γ': Type*} [Inhabited Γ] [Inhabited Γ'] {T: Turing.Tape Γ} (f: PointedMap Γ Γ'): (T.map f).nth i = f.f (T.nth i) := by
  cases i with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact ListBlank.nth_map f T.right n
  | negSucc n => exact ListBlank.nth_map f T.left n

@[simp]
lemma default_nth {Γ: Type*} [Inhabited Γ]: nth default i = default (α:=Γ) := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

@[simp]
lemma map_default {Γ Γ': Type*} [Inhabited Γ] [Inhabited Γ'] {f: PointedMap Γ Γ'}: Turing.Tape.map f default = default :=
  ext fun _ => by simp

end Turing.Tape

namespace TM.Table.Machine

def translated (M: Machine l s) (S S': Symbol s): Machine l s :=
  M.map' <| λ lab sym _ ↦ match M.get lab (swap S S' sym) with
  | .halt => .halt
  | .next sym' dir lab' => .next (swap S S' sym') dir lab'

@[simp]
lemma translated.involutive {M: Machine l s}: (M.translated S S').translated S S' = M := by
  ext lab sym
  simp only [translated, Machine.map'_get, swap.swap_swap]
  cases M.get lab sym <;> simp

variable {S S': Symbol s} (hS: default ≠ S) (hS': default ≠ S')

instance translated.transformation: Transformation (l:=l) (s:=s) (λ C ↦ ⟨C.state, Turing.Tape.translate C.tape S S' hS hS'⟩) (λ M ↦ Machine.translated M S S') where
  fCinv C := congrArg (Config.mk C.state) (Turing.Tape.ext fun i => by simp [Turing.Tape.translate, Turing.Tape.translator])
  fMinv _ := translated.involutive
  simulate {M A B} hAB := by
    obtain ⟨sym, dir, hAnxt, hBtape⟩ := Machine.step.some_rev hAB
    refine Machine.step.some' (sym' := swap S S' sym) (dir := dir) ?_ rfl ?_
    · simp only [translated, Machine.map'_get, Turing.Tape.translate, Turing.Tape.map,
        Turing.Tape.translator, swap.swap_swap, hAnxt]
    · rw [hBtape, Turing.Tape.translate, Turing.Tape.map_move, Turing.Tape.map_write]; rfl

lemma translated.equi_halts: (M, C) =H (M.translated S S', ⟨C.state, C.tape.translate S S' hS hS'⟩) :=
  translated.transformation hS hS' |>.equi_halts

lemma translated.equi_halts' {M: Machine l s} (hS: default ≠ S) (hS': default ≠ S'): (M, default) =H (M.translated S S', default) := by
  have heq := translated.equi_halts (M := M) (C := default) hS hS'
  rw [show (default : Config l s).tape = default from rfl, Turing.Tape.translate,
    Turing.Tape.map_default] at heq
  exact heq
