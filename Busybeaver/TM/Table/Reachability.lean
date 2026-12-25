-- TODO: Remove this and keep only Busybeaver.TM.Model.Reachability
import Busybeaver.TM.Table

namespace TM.Table

variable {M: Machine l s}

notation (priority:=high) s₁ "-[" M "]->" s₂ => Machine.step M s₁ = @Option.some (Config _ _) s₂

namespace Machine.step

lemma deterministic (hB: A -[M]-> B) (hC: A -[M]-> C): B = C :=
  Option.some.inj (hB.symm.trans hC)

@[simp]
lemma some (h: M.get q T.head = .next sym' dir q'): M.step ⟨q, T⟩ = some ⟨q', T.write sym' |>.move dir⟩ := by
  simp only [Machine.step, h]

@[simp]
lemma some' (h: M.get q sym = .next sym' dir q') (hsym: sym = T.head) (hT: T' = (T.write sym' |>.move dir)): M.step ⟨q, T⟩ = .some ⟨q', T'⟩ :=
  hT ▸ some (hsym ▸ h)

@[simp]
lemma some_rev (h: M.step B = .some C): ∃ sym dir, M.get B.state B.tape.head = .next sym dir C.state ∧ C.tape = (B.tape.write sym |>.move dir) := by
  unfold Machine.step at h
  cases hget : M.get B.state B.tape.head with
  | halt => rw [hget] at h; cases h
  | next sym dir q' => rw [hget] at h; cases h; exact ⟨sym, dir, rfl, rfl⟩

@[simp]
lemma none: (M.step c = .none) ↔ M.get c.state c.tape.head = .halt := by
  unfold Machine.step
  cases h : M.get c.state c.tape.head <;> simp

end Machine.step

inductive Machine.Multistep (M: Machine l s): ℕ → Config l s → Config l s → Prop
| refl {C} : M.Multistep 0 C C
| succ {A B C n} : (A -[M]-> B) → M.Multistep n B C → M.Multistep (.succ n) A C

notation (priority:=high) s₁ "-["M"]{"k"}->" s₂ => Machine.Multistep M k s₁ s₂

inductive Machine.Progress (M: Machine l s) : Config l s → Config l s → Prop
| single {C C'} : (C -[M]-> C') → M.Progress C C'
| step {A B C} : (A -[M]-> B) → M.Progress B C → M.Progress A C

notation A " -[" M "]->+ " B => Machine.Progress M A B

inductive Machine.EvStep (M: Machine l s): Config l s → Config l s → Prop
| refl {C} : M.EvStep C C
| step {A B C} : (A -[M]-> B) → M.EvStep B C → M.EvStep A C

notation A " -["M"]->* " B => Machine.EvStep M A B

namespace Machine.Multistep

instance decidable: Decidable (A -[M]{n}-> B) := by
  induction n generalizing A with
  | zero => exact decidable_of_iff (A = B) ⟨fun h => h ▸ .refl, fun | .refl => rfl⟩
  | succ n IH =>
    cases hMA : M.step A with
    | none => exact isFalse fun | .succ h _ => by rw [hMA] at h; cases h
    | some C =>
      exact decidable_of_iff (C -[M]{n}-> B)
        ⟨.succ hMA, fun | .succ h hCB => by rw [hMA] at h; cases h; exact hCB⟩

theorem trans (hA: A -[M]{n}-> B) (hB: B -[M]{n'}-> C): A -[M]{n + n'}-> C := by
  induction hA with
  | refl => rw [Nat.zero_add]; exact hB
  | succ hAI _ IH => rw [Nat.succ_add]; exact succ hAI (IH hB)

theorem deterministic (hB: A -[M]{n}-> B) (hC: A -[M]{n}-> C): B = C := by
  induction hB generalizing C with
  | refl => cases hC; rfl
  | succ hIB _ IH =>
    cases hC with
    | succ hAI' hIC' => rw [hAI'] at hIB; cases hIB; exact IH hIC'

instance: Trans (M.Multistep n) (M.Multistep n') (M.Multistep (n + n')) where
  trans := trans

lemma single (h: A -[M]-> B): A -[M]{1}-> B := succ h refl

lemma single' (h: A -[M]{1}-> B): A -[M]-> B := match h with | .succ hAC .refl => hAC

lemma tail (h: A -[M]{n}-> B) (h': B -[M]-> C): A -[M]{n + 1}-> C := trans h (single h')

lemma split (h: A -[M]{n + k}-> B): ∃C, (A -[M]{n}-> C) ∧ (C -[M]{k}-> B) := by
  induction n generalizing A B with
  | zero => exact ⟨A, .refl, by rwa [Nat.zero_add] at h⟩
  | succ n' IH =>
    rw [Nat.succ_add] at h
    cases h with
    | succ hAX hXB =>
      obtain ⟨C, hXC, hCB⟩ := IH hXB
      exact ⟨C, .succ hAX hXC, hCB⟩

lemma split' (h: A -[M]{n}-> B) (hn: n = k₁ + k₂): ∃C, (A -[M]{k₁}-> C) ∧ (C -[M]{k₂}-> B) :=
  split (hn ▸ h)

lemma split_le (hB: A -[M]{n}-> B) (hC: A -[M]{k}-> C) (hk: k ≤ n): C -[M]{n - k}-> B := by
  obtain ⟨D, hAD, hDB⟩ := split (n := k) (k := n - k) (by rwa [Nat.add_sub_of_le hk])
  rwa [deterministic hAD hC] at hDB

lemma split_add (hB: A -[M]{n}-> B) (hC: A -[M]{n + k}-> C): B -[M]{k}-> C := by
  obtain ⟨C', hAC', hC'B⟩ := hC.split
  rwa [deterministic hAC' hB] at hC'B

lemma to_evstep (h: A -[M]{n}-> B): A -[M]->* B := by
  induction h with
  | refl => exact .refl
  | succ hAB _ IH => exact .step hAB IH

lemma get_prefix (h: A -[M]{n}-> B) (hk: k ≤ n): ∃C, A -[M]{k}-> C := by
  obtain ⟨C, hAC, _⟩ := split (n := k) (k := n - k) (by rwa [Nat.add_sub_of_le hk])
  exact ⟨C, hAC⟩

lemma tail_rec
    {motive: (n: ℕ) → (A B: Config l s) → (A -[M]{n}-> B) → Prop}
    (refl: (C: Config l s) → motive 0 C C refl) {n: ℕ} {A B: Config l s} (h: A -[M]{n}-> B)
    (tail: (A B C: Config l s) → (n: ℕ) → (hBC: B -[M]-> C) → (hAB: A -[M]{n}-> B) → (IH: motive n A B hAB) →
      motive n.succ A C (trans hAB (single hBC))):
    motive n A B h := by
  induction n generalizing A B with
  | zero => cases h; exact refl A
  | succ n IH =>
    obtain ⟨C, hAC, hCB⟩ := h.split
    exact tail A C B n hCB.single' hAC (IH hAC)

end Machine.Multistep

namespace Machine.Progress

lemma trans (hA: A -[M]->+ B) (hB: B -[M]->+ C): A -[M]->+ C := by
  induction hA with
  | single h => exact step h hB
  | step hAB _ IH => exact step hAB (IH hB)

instance: IsTrans (Config l s) M.Progress where
  trans _ _ _ := trans

lemma to_multistep (h: A -[M]->+ B): ∃ n, A -[M]{n+1}-> B := by
  induction h with
  | single h => exact ⟨0, .single h⟩
  | step hAB _ IH => obtain ⟨n, hn⟩ := IH; exact ⟨n + 1, .succ hAB hn⟩

lemma to_evstep (h: A -[M]->+ B): A -[M]->* B := by
  induction h with
  | single h => exact .step h .refl
  | step hAI _ IH => exact .step hAI IH

lemma from_multistep (h: A -[M]{n + 1}-> B): A -[M]->+ B := by
  induction n generalizing A with
  | zero => exact .single (Multistep.single' h)
  | succ n IH => cases h with | succ hAI hIB => exact .step hAI (IH hIB)

lemma from_multistep' (hn: n > 0) (h: A -[M]{n}-> B): A -[M]->+ B :=
  match n, hn, h with | _ + 1, _, h => from_multistep h

end Machine.Progress

namespace Machine.EvStep

lemma trans (hA: A -[M]->* B) (hB: B -[M]->* C): A -[M]->* C := by
  induction hA with
  | refl => exact hB
  | step hAI _ IH => exact step hAI (IH hB)

instance: IsTrans (Config l s) M.EvStep where
  trans _ _ _ := trans

lemma to_multistep (h: A -[M]->* B): ∃n, A -[M]{n}-> B := by
  induction h with
  | refl => exact ⟨0, .refl⟩
  | step hAI _ IH => obtain ⟨n, hn⟩ := IH; exact ⟨n + 1, .succ hAI hn⟩

end Machine.EvStep

instance: Trans M.Progress M.EvStep M.Progress where
  trans hA hB := by
    induction hB with
    | refl => exact hA
    | step hBI _ IH => exact IH (hA.trans (.single hBI))

instance: Trans M.EvStep M.Progress M.Progress where
  trans hA hB := by
    induction hA with
    | refl => exact hB
    | step hAI _ IH => exact .step hAI (IH hB)

/--
Holds if `M` halts in _exactly_ `n` steps from `A`
-/
def Machine.halts_in (M: Machine l s) (n: ℕ) (A: Config l s): Prop := ∃ C, M.LastState C ∧ A -[M]{n}-> C

def Machine.halts (M: Machine l s) (A: Config l s): Prop := ∃ n, M.halts_in n A

namespace Machine.halts_in

lemma no_multistep (hM: M.LastState A): ¬(A -[M]{n + 1}-> C) := by
  intro hAC; cases hAC with | succ hAB _ =>
  simp only [Machine.LastState, Option.isNone_iff_eq_none] at hM
  rw [hM] at hAB; cases hAB

lemma no_multistep' (hM: M.LastState A) (hn: 0 < n): ¬(A -[M]{n}-> C) :=
  Nat.sub_one_add_one_eq_of_pos hn ▸ no_multistep hM

lemma no_progress (hM: M.LastState A): ¬(A -[M]->+ B) := fun hAC =>
  let ⟨_, hn⟩ := hAC.to_multistep; no_multistep hM hn

lemma evstep_same (hM: M.LastState A) (h: A -[M]->* B): A = B :=
  match h with
  | .refl => rfl
  | .step hAB _ => absurd (Multistep.single hAB) (no_multistep hM)

lemma orders (h: M.halts_in n A) (hB: B -[M]{k}-> A): M.halts_in (k + n) B :=
  let ⟨C, cLast, cReach⟩ := h; ⟨C, cLast, hB.trans cReach⟩

lemma from_last (h: M.LastState C): M.halts_in 0 C := ⟨C, h, .refl⟩

lemma exceeds (hM: M.halts_in k A) (hn: k < n): ¬(A -[M]{n}-> B) := fun hAB =>
  let ⟨_, hCL, hAC⟩ := hM
  no_multistep' hCL (Nat.sub_pos_of_lt hn) (Multistep.split_le hAB hAC hn.le)

lemma precedes (hM: M.halts_in k A) (hAB: A -[M]{n}-> B) (hk: n ≤ k): M.halts_in (k - n) B :=
  let ⟨C, hCl, hAC⟩ := hM; ⟨C, hCl, Multistep.split_le hAC hAB hk⟩

lemma within (hM: M.halts_in k A) (hB: A -[M]{n}-> B) : n ≤ k :=
  Nat.le_of_not_lt fun hk => exceeds hM hk hB

lemma deterministic (hMk: M.halts_in k A) (hMn: M.halts_in n A): k = n :=
  Nat.le_antisymm (let ⟨_, _, hk⟩ := hMk; within hMn hk) (let ⟨_, _, hn⟩ := hMn; within hMk hn)

lemma split (hM: M.halts_in n A) (hn: k ≤ n): ∃B, A -[M]{k}-> B :=
  let ⟨_, _, hC⟩ := hM; hC.get_prefix hn

instance decidable: Decidable (M.halts_in n A) := by
  induction n generalizing A with
  | zero =>
    exact decidable_of_iff (M.LastState A)
      ⟨fun hA => ⟨A, hA, .refl⟩, fun ⟨_, Cl, Cr⟩ => by cases Cr; exact Cl⟩
  | succ n IH =>
    cases hM : M.step A with
    | none =>
      exact isFalse fun ⟨_, _, Cr⟩ =>
        no_multistep (by simp [Machine.LastState, hM]) Cr
    | some B =>
      exact decidable_of_iff (M.halts_in n B)
        ⟨fun hB => by rw [Nat.add_comm]; exact orders hB (.single hM),
         fun ⟨C, Cl, Cr⟩ => by cases Cr with | succ hB hBC => rw [hM] at hB; cases hB; exact ⟨C, Cl, hBC⟩⟩

end Machine.halts_in

namespace Machine.halts

lemma mono (h: A -[M]{n}-> B) (hM: M.halts B): M.halts A :=
  let ⟨nb, hnb⟩ := hM; ⟨n + nb, halts_in.orders hnb h⟩

lemma tail (h: A -[M]{n}-> B) (hM: M.halts A): M.halts B :=
  let ⟨k, hk⟩ := hM; ⟨k - n, halts_in.precedes hk h (halts_in.within hk h)⟩

lemma skip (h: A -[M]{n}-> B) (hM: ¬(M.halts B)): ¬(M.halts A) :=
  fun hA => hM (tail h hA)

lemma skip_evstep (h: A -[M]->* B) (hM: ¬(M.halts B)): ¬(M.halts A) :=
  let ⟨_, hAB⟩ := h.to_multistep; skip hAB hM

lemma skip_next (h: A -[M]-> B) (hM: ¬(M.halts B)): ¬(M.halts A) :=
  skip (.single h) hM

end Machine.halts

/--
Monad for computations that prove (non-)termination of machine M
-/
inductive HaltM {l s: ℕ} (M: TM.Table.Machine l s) (α: Type u)
| unknown: α → HaltM M α
| halts_prf n C : M.LastState C ∧ (default -[M]{n}-> C) → HaltM M α
| loops_prf : ¬(M.halts init) → HaltM M α

namespace HaltM

variable {l s: ℕ}

instance (M: TM.Table.Machine l s): Monad (HaltM M) where
  pure := .unknown
  bind := λ m f ↦ match m with
    | .unknown v => f v
    | .halts_prf n C p => .halts_prf n C p
    | .loops_prf p => .loops_prf p

def decided: HaltM M α → Bool
| .unknown _ => False
| _ => True

end HaltM

def Machine.stepH
    (M: TM.Table.Machine l s) (σ: {s // init -[M]{k}-> s}): HaltM M {s' // init -[M]{k + 1}-> s'} :=
  match hi : M.step σ.val with
  | .none => .halts_prf k σ.val ⟨by simp [Machine.LastState, hi], σ.prop⟩
  | .some nxt => .unknown ⟨nxt, σ.prop.tail hi⟩

end TM.Table
