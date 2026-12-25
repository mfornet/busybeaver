import Busybeaver.Deciders.Skelet.Skelet17.Abstract

/-!
# Skelet #17 — level 6: the `Base k → Base (k+1)` induction

Port of Coq `Section Sk` (lines 4276–6324): the family `Base k` of milestone
configurations `(1, [2^2k, 2^(2k-1), …, 2, 0])` and the machinery showing each
is reachable from the previous one.
-/

namespace Deciders.Skelet.Skelet17

/-! ### General arithmetic & `divpow2r` cancellation rules -/

private lemma mul2_add1_mod2 (k : ℕ) : (k * 2 + 1) % 2 = 1 := by
  rw [Nat.add_mod, Nat.mul_mod_left]

private lemma mul2_mod2 (k : ℕ) : (k * 2) % 2 = 0 := Nat.mul_mod_left k 2

private lemma two_pow_succ_div2 (n : ℕ) : 2 ^ (n + 1) / 2 = 2 ^ n := by
  rw [pow_succ, Nat.mul_div_cancel _ Nat.zero_lt_two]

private lemma two_pow_succ_sub1_div2 (n : ℕ) : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
  have hpos := Nat.two_pow_pos n
  have h : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
    rw [pow_succ']; omega
  rw [h, Nat.mul_add_div Nat.zero_lt_two]; rfl

private lemma divpow2r_pow2_succ (n j : ℕ) : divpow2r (2 ^ (n + 1)) (j + 1) = divpow2r (2 ^ n) j := by
  rw [← divpow2r_div2, two_pow_succ_div2]

private lemma divpow2r_pow2sub1_succ (n j : ℕ) :
    divpow2r (2 ^ (n + 1) - 1) (j + 1) = divpow2r (2 ^ n - 1) j := by
  rw [← divpow2r_div2, two_pow_succ_sub1_div2]

/-- General cancellation rule for `Embanked` when `s_1 = 2 ^ toL s1 - 1`:
the identical `divpow2r (2 ^ toL s1 - 1) (i + 2)` terms on both sides drop out. -/
private lemma embanked_a7_cancel_s1 {s1 s7 : S17} {h_1 s_2 h_2 : ℕ}
    (h : Embanked s1 s7 (2 ^ toL s1 - 1) h_1 s_2 h_2) (i : ℕ) :
    ai (i + 2) s1 + (if i + 2 = toL s1 - 1 then 1 else 0)
      + divpow2r s_2 (i + 1) + divpow2r h_2 i
    = ai i s7 + divpow2r h_1 (i + 1) := by
  have h7 := (embanked_fields h).2.1 i
  refine Nat.add_right_cancel (m := divpow2r (2 ^ toL s1 - 1) (i + 2)) ?_
  calc _ = ai (i + 2) s1 + (if i + 2 = toL s1 - 1 then 1 else 0)
            + divpow2r (2 ^ toL s1 - 1) (i + 2) + divpow2r s_2 (i + 1) + divpow2r h_2 i := by
          ac_rfl
    _ = _ := h7

/-- General closed form for `2 * divpow2r (2^N) j - divpow2r (2^N - 1) (j + 1)`. -/
private lemma base_divpow2r_val (N j : ℕ) :
    divpow2r (2 ^ N) j + divpow2r (2 ^ N) j =
      divpow2r (2 ^ N - 1) (j + 1) +
        if j + 1 < N then 3 * 2 ^ (N - j - 2)
        else if j + 1 = N then 2
        else if j = N then 2
        else 0 := by
  rcases Nat.lt_trichotomy (j + 1) N with h | h | h
  · rw [ite_eq_left h]
    rw [divpow2r_pow2 j N (Nat.le_of_lt h), divpow2r_pow2sub1 (j + 1) N h]
    have h1 : N - (j + 1) = (N - j - 2) + 1 := by omega
    have h2 : N - (j + 1 + 1) = N - j - 2 := by omega
    rw [h1, h2, two_pow_succ']; omega
  · subst h
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
      divpow2r_pow2 j (j + 1) le_rfl, divpow2r_pow2sub1_small le_rfl, Nat.sub_self, pow_zero]; rfl
  · rw [ite_eq_right (Nat.not_lt_of_gt h), ite_eq_right (Nat.ne_of_gt h)]
    rw [divpow2r_pow2sub1_small (Nat.le_of_lt h)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hgt
    · rw [ite_eq_left rfl, divpow2r_pow2_1]
    · rw [ite_eq_right (Nat.ne_of_gt hgt), divpow2r_pow2_small hgt]

/-- General closed form for `2 * divpow2r (2^N - 1) u - divpow2r (2^N - 1) (u + 1)`. -/
private lemma zihio_divpow2r_val (N u : ℕ) :
    divpow2r (2 ^ N - 1) u + divpow2r (2 ^ N - 1) u =
      divpow2r (2 ^ N - 1) (u + 1) +
        if u + 1 < N then 3 * 2 ^ (N - u - 2)
        else if u + 1 = N then 2
        else 0 := by
  rcases Nat.lt_trichotomy (u + 1) N with h | h | h
  · rw [ite_eq_left h]
    rw [divpow2r_pow2sub1 u N (Nat.le_of_lt h), divpow2r_pow2sub1 (u + 1) N h]
    have h1 : N - (u + 1) = (N - u - 2) + 1 := by omega
    have h2 : N - (u + 1 + 1) = N - u - 2 := by omega
    rw [h1, h2, two_pow_succ']; omega
  · subst h
    rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
      divpow2r_pow2sub1 u (u + 1) le_rfl, divpow2r_pow2sub1_small le_rfl, Nat.sub_self, pow_zero]; rfl
  · rw [ite_eq_right (Nat.not_lt_of_gt h), ite_eq_right (Nat.ne_of_gt h)]
    rw [divpow2r_pow2sub1_small (Nat.le_of_lt_succ h), divpow2r_pow2sub1_small (Nat.le_of_lt h)]

/-- Coq `Base` (Section hypothesis `k ≠ 0` is threaded explicitly). -/
inductive BaseS (k : ℕ) : S17 → Prop
  | intro (s : S17)
      (a0 : s.1 = 1)
      (a : ∀ i, ai i s = if i < k * 2 then 2 ^ (k * 2 - i) else 0)
      (l : toL s = k * 2 + 1) :
      BaseS k s

lemma baseS_inv {k : ℕ} {s : S17} (h : BaseS k s) :
    s.1 = 1 ∧ (∀ i, ai i s = if i < k * 2 then 2 ^ (k * 2 - i) else 0) ∧
      toL s = k * 2 + 1 := by
  cases h with | intro a0 a l => exact ⟨a0, a, l⟩

/-- Entries of a `Base` list are all even. -/
lemma baseS_allEven {k : ℕ} {x : ℕ} {xs : List ℕ}
    (ha : ∀ i, ai i (x, xs) = if i < k * 2 then 2 ^ (k * 2 - i) else 0) :
    AllEven xs := by
  intro a hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
  have h1 := ha i
  simp only [ai] at h1
  rw [List.getD_eq_getElem _ _ hi] at h1
  rw [h1]
  split_ifs with hc
  · exact pow2_even (Nat.ne_of_gt (Nat.sub_pos_of_lt hc))
  · exact ⟨0, rfl⟩

/-- Coq `Base_embanked` (the first embanked step out of a base camp). -/
lemma Base_embanked {k : ℕ} (hk : k ≠ 0) {s1 : S17} (HB : BaseS k s1) :
    ∃ s7 s_1 s_2,
      Embanked s1 s7 s_1 (2 ^ (k * 2) - 1) s_2 (2 ^ (k * 2)) ∧
      Add2 (k * 2 + 1) s1 s7 := by
  obtain ⟨x, xs⟩ := s1
  obtain ⟨ha0, ha, hal⟩ := baseS_inv HB
  simp only at ha0
  subst ha0
  rw [toL_def] at hal
  have hk2 : 2 ≤ k * 2 := by omega
  have hxs_ne : xs ≠ [] := fun h => by simp [h] at hal
  have hlast : xs.getLast hxs_ne = 0 := by
    have h1 : xs.getLast hxs_ne = xs.getD (k * 2) 0 := by
      rw [List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by omega)]
      congr 1; omega
    have h2 := ha (k * 2)
    simp only [ai] at h2
    rw [h1, h2, ite_eq_right (Nat.lt_irrefl _)]
  have hxs_eq : xs = xs.dropLast ++ [0] := by
    conv_lhs => rw [← List.dropLast_append_getLast hxs_ne]
    rw [hlast]
  have hdl_len : xs.dropLast.length = k * 2 := by
    rw [List.length_dropLast, hal, Nat.add_sub_cancel]
  have hnz : Nonzero xs.dropLast := by
    intro a hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    rw [hdl_len] at hi
    have hgd : xs.dropLast[i] = xs.getD i 0 := by
      rw [List.getElem_dropLast, List.getD_eq_getElem _ _ (by omega)]
    have h2 := ha i
    simp only [ai] at h2
    rw [hgd, h2, ite_eq_left hi]
    exact Nat.ne_of_gt (Nat.two_pow_pos _)
  have hev : AllEven xs := baseS_allEven ha
  have hwf1 : WF1 (1, xs) := hxs_eq ▸ WF1.intro 1 xs.dropLast 0 hnz
  have htn : toN (1, xs) = 0 := toN_allEven hev
  have hts : toS (1, xs) = false := by
    obtain ⟨I1, _⟩ := toN_zero_shape (by rwa [toN_def] at htn)
    rw [toS_def, I1]
    cases xs.length <;> rfl
  have hpow2k : 0 < 2 ^ (k * 2) := Nat.two_pow_pos _
  have hpow2ks : (2:ℕ) ^ (k * 2 + 1) = 2 ^ (k * 2) + 2 ^ (k * 2) := two_pow_succ' _
  have hpow2km : (2:ℕ) ^ (k * 2) = 2 ^ (k * 2 - 1) + 2 ^ (k * 2 - 1) := by
    conv_lhs => rw [show k * 2 = (k * 2 - 1) + 1 by omega]
    exact two_pow_succ' _
  have ha1 : ai 0 (1, xs) = 2 ^ (k * 2) := by
    rw [ha 0, ite_eq_left (by omega), Nat.sub_zero]
  have ha2 : ai 1 (1, xs) = 2 ^ (k * 2 - 1) := by
    rw [ha 1, ite_eq_left (by omega)]
  have htl : toL (1, xs) = k * 2 + 1 := by rw [toL_def, hal]
  obtain ⟨s6, s_1, h_1, s_2, h_2, Hwemb⟩ := weakly_embanked_precond hwf1 hts htn
    (by rw [htl]; omega) ⟨0, rfl⟩ (by rw [htl]; omega)
    (by rw [ha1, htl, Nat.add_sub_cancel]; omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, n3e, n4e, n5e, n6e, a60, -⟩ :=
    weaklyEmbanked_fields Hwemb
  rw [htl] at n3e n4e n5e n6e a60
  rw [Nat.add_sub_cancel] at n4e n5e
  rw [ha1] at n5e n6e
  rw [show k * 2 + 1 - 2 = k * 2 - 1 by clear * -; omega] at n6e a60
  rw [ha2] at a60
  have hs_1 : s_1 = 2 ^ (k * 2 + 1) - 1 := by clear * - n3e; omega
  have hh_1 : h_1 = 2 ^ (k * 2) - 1 := by clear * - n4e; omega
  have hs_2 : s_2 = 2 ^ (k * 2 + 1) := by clear * - n5e hpow2ks; omega
  have hh_2 : h_2 = 2 ^ (k * 2) := by clear * - n6e hpow2km; omega
  have e50 : divpow2r (2 ^ (k * 2 + 1)) 0 = 2 ^ (k * 2) := by
    simpa only [Nat.add_sub_cancel] using divpow2r_pow2 0 (k * 2 + 1) (Nat.succ_pos _)
  have e40 : divpow2r (2 ^ (k * 2) - 1) 0 = 2 ^ (k * 2 - 1) :=
    divpow2r_pow2sub1 0 (k * 2) (by omega)
  have e31 : divpow2r (2 ^ (k * 2 + 1) - 1) 1 = 2 ^ (k * 2 - 1) := by
    simpa only [show k * 2 + 1 - 2 = k * 2 - 1 by omega] using divpow2r_pow2sub1 1 (k * 2 + 1) (by omega)
  rw [hs_1, hh_1, hs_2, e50, e40, e31] at a60
  have ha60 : s6.1 = 2 ^ (k * 2) + 1 := by clear * - a60 hpow2km; omega
  obtain ⟨s7, Hemb⟩ := embanked_precond Hwemb (by clear * - ha60 hh_2; omega)
  have Hemb' : Embanked (1, xs) s7 (2 ^ toL (1, xs) - 1) (2 ^ (k * 2) - 1)
      (2 ^ (k * 2 + 1)) (2 ^ (k * 2)) := by
    rwa [htl, ← hs_1, ← hh_1, ← hs_2, ← hh_2]
  have HAdd : Add2 (k * 2 + 1) (1, xs) s7 := by
    refine Add2.intro _ _ _ fun j => ?_
    cases j with
    | zero =>
      obtain ⟨a70, -, -, -, hs7n, -⟩ := embanked_fields Hemb
      rw [htl, hs7n, Nat.sub_zero, hs_1, hh_1, hs_2, hh_2, e50, e40, e31, ha2,
        show k * 2 + 1 - 2 = k * 2 - 1 by omega] at a70
      simp only [ai']
      rw [ite_eq_right (Nat.zero_ne_add_one _)]
      clear * - a70; omega
    | succ j =>
      have haj := embanked_a7_cancel_s1 Hemb' j
      rw [htl, Nat.add_sub_cancel, divpow2r_pow2_succ, Nat.add_assoc,
        base_divpow2r_val (k * 2) j] at haj
      have hcancel : ai j s7 = ai (j + 2) (1, xs) + (if j + 2 = k * 2 then 1 else 0) +
          if j + 1 < k * 2 then 3 * 2 ^ (k * 2 - j - 2)
          else if j + 1 = k * 2 then 2
          else if j = k * 2 then 2 else 0 := by
        clear * - haj; omega
      simp only [ai']
      rw [hcancel, ha j, ha (j + 2)]
      clear * - hk2
      rcases Nat.lt_trichotomy (j + 1) (k * 2) with h | h | h
      · rw [ite_eq_left (Nat.lt_of_succ_lt h), ite_eq_left h,
          ite_eq_right (show ¬j + 1 = k * 2 + 1 by omega)]
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with heq | hlt
        · rw [ite_eq_right (Nat.lt_irrefl _ ∘ (heq ▸ ·)), ite_eq_left heq,
            show k * 2 - j = 2 by omega]; rfl
        · rw [ite_eq_left hlt, ite_eq_right (Nat.ne_of_lt hlt),
            show k * 2 - (j + 2) = k * 2 - j - 2 by omega]
          have hp : 2 ^ (k * 2 - j) = 4 * 2 ^ (k * 2 - j - 2) := by
            conv_lhs => rw [show k * 2 - j = (k * 2 - j - 2) + 2 by omega]
            rw [pow_add, show (2:ℕ) ^ 2 = 4 from rfl]; exact Nat.mul_comm _ 4
          omega
      · rw [ite_eq_left (by omega : j < k * 2), ite_eq_right (by omega : ¬j + 1 < k * 2), ite_eq_left h,
          ite_eq_right (by omega : ¬j + 2 < k * 2), ite_eq_right (by omega : ¬j + 2 = k * 2),
          ite_eq_right (by omega : ¬j + 1 = k * 2 + 1), show k * 2 - j = 1 by omega]; rfl
      · rw [ite_eq_right (Nat.not_lt_of_gt h), ite_eq_right (Nat.ne_of_gt h),
          ite_eq_right (by omega : ¬j < k * 2), ite_eq_right (by omega : ¬j + 2 < k * 2),
          ite_eq_right (by omega : ¬j + 2 = k * 2)]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hgt
        · rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (Nat.ne_of_gt hgt), ite_eq_right (show ¬j + 1 = k * 2 + 1 by omega)]
  exact ⟨s7, s_1, s_2, hh_1 ▸ hh_2 ▸ Hemb, HAdd⟩

/-- Coq `Base_embanked_batch`. -/
lemma Base_embanked_batch {k : ℕ} (hk : k ≠ 0) {e : S17} (HB : BaseS k e) :
    ∃ ne, EmbankedBatch (k * 2 + 1) e ne (2 ^ (k * 2) - 1) (2 ^ (k * 2)) ∧
      toL ne = k * 2 + 1 ∧ ai' 0 ne = 1 ∧ ai' 1 ne = 2 ^ (k * 2) + 2 ∧
      Add2s (k * 2 + 1) e ne := by
  obtain ⟨ne0, s_1, s_2, He, Ha⟩ := Base_embanked hk HB
  obtain ⟨ne, Hne⟩ := embanked_embanked_batch He Ha
  obtain ⟨ha0, ha, hal⟩ := baseS_inv HB
  obtain ⟨Ha0, Ha1⟩ := embanked_batch_a0_a1 Hne
  rw [mul2_add1_mod2] at Ha0 Ha1
  refine ⟨ne, Hne, by rw [← embanked_batch_len Hne, hal], ?_, ?_, embanked_batch_Add2s Hne⟩
  · simp only [ai'] at Ha0 ⊢; rw [Ha0, ha0]
  · simp only [ai'] at Ha1 ⊢
    have h0 := ha 0
    rw [ite_eq_left (by omega), Nat.sub_zero] at h0
    rw [Ha1, h0, Nat.one_mul]

/-- Coq `embanked_batch_precond''`. -/
lemma embanked_batch_precond'' {k : ℕ} {i : ℕ} {e ne : S17} {h_1 h_2 : ℕ}
    (Heb : EmbankedBatch i e ne h_1 h_2)
    (hl : toL ne = k * 2 + 1)
    (Ha0 : ai' 0 ne < 2 ^ (k * 2) * 2 - 1)
    (Ha1 : ai' 1 ne < 2 ^ (k * 2) * 3) :
    ∃ n'ne, match i % 2 with
      | 0 => EmbankedBatch (ctzS (h_1 - 1)) ne n'ne (h_1 - 1) h_2
      | _ => EmbankedBatch (ctzS h_2 + 1) ne n'ne h_1 (h_2 + 1) := by
  refine embanked_batch_precond' Heb ?_ ?_
  · rw [hl, pow_succ]; exact Ha0
  · rw [hl, Nat.add_sub_cancel]; exact Ha1

private lemma paired_add2_indicator (i c : ℕ) :
    (if i + 1 ≤ c + 1 ∧ (i + 1) % 2 = (c + 1) % 2 then 2 else 0)
      + (if i + 1 ≤ c ∧ (i + 1) % 2 = c % 2 then 2 else 0)
      = if i ≤ c then 2 else 0 := by
  rcases Nat.lt_trichotomy i c with h | rfl | h
  · have hle : i ≤ c := Nat.le_of_lt h
    have h1 : i + 1 ≤ c + 1 := Nat.succ_le_succ hle
    have h2 : i + 1 ≤ c := h
    simp only [h1, h2, hle, true_and, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one (i + 1) with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
      simp [hi, hc, Nat.add_mod]
  · simp [Nat.not_succ_le_self]
  · simp [Nat.not_le_of_gt h, Nat.not_le_of_gt (Nat.lt_succ_of_lt h)]

/-- Balance of `ai i` across one paired `h₂`-increment batch (`ctzS m + 1`) and
its matching `h₁`-decrement batch (`ctzS m`). -/
private lemma add2s_pair_sum {e1 e2 e3 e4 : S17} {m i : ℕ}
    (h12 : Add2s (ctzS m + 1) e1 e2) (h34 : Add2s (ctzS m) e3 e4) :
    ai i e2 + ai i e4 + 2 * (m / 2 ^ i) = ai i e1 + ai i e3 + 2 * ((m + 1) / 2 ^ i) := by
  have h1 := add2s_inv h12 (i + 1)
  have h2 := add2s_inv h34 (i + 1)
  simp only [ai'] at h1 h2
  have hs := le_ctzS_sum i m
  have qp := paired_add2_indicator i (ctzS m)
  clear h12 h34
  omega

/-- Single `h₂`-increment batch step with tracked `toL`, `ai' 0`, and `ai' 1`. -/
private lemma embanked_inc_step {k m j i0 : ℕ} {e0 e1 : S17}
    (hj : j < 2 ^ (k * 2) - 1)
    (ha0 : ai' 0 e1 < 2 ^ (k * 2) * 2 - 1) (ha1 : ai' 1 e1 < 2 ^ (k * 2) * 3)
    (Heb : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + j))
    (hi0 : i0 % 2 = 1) (hl : toL e1 = k * 2 + 1) :
    ∃ e2, EmbankedBatch (ctzS j + 1) e1 e2 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (j + 1)) ∧
      toL e2 = k * 2 + 1 ∧
      ai' 0 e2 = ai' 0 e1 + (1 - (ctzS j + 1) % 2) * 2 ∧
      ai' 1 e2 = ai' 1 e1 + (ctzS j + 1) % 2 * 2 := by
  obtain ⟨e2, hb⟩ := embanked_batch_precond'' (k := k) Heb hl ha0 ha1
  rw [hi0] at hb
  have Hb : EmbankedBatch (ctzS j + 1) e1 e2
      (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (j + 1)) := by
    have h : EmbankedBatch (ctzS (2 ^ (k * 2) + j) + 1) e1 e2
        (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + j + 1) := hb
    rwa [ctzS_add hj, Nat.add_assoc] at h
  obtain ⟨Ha0, Ha1⟩ := embanked_batch_a0_a1 Hb
  exact ⟨e2, Hb, by rw [← embanked_batch_len Hb, hl], Ha0, Ha1⟩

/-- Single `h₁`-decrement batch step with tracked `toL`, `ai' 0`, and `ai' 1`. -/
private lemma embanked_dec_step {k j m i0 : ℕ} {e0 e1 : S17}
    (hk0 : 0 < k * 2) (hj : j < 2 ^ (k * 2) - 1)
    (ha0 : ai' 0 e1 < 2 ^ (k * 2) * 2 - 1) (ha1 : ai' 1 e1 < 2 ^ (k * 2) * 3)
    (Heb : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - j) (2 ^ (k * 2) + m))
    (hi0 : i0 % 2 = 0) (hl : toL e1 = k * 2 + 1) :
    ∃ e2, EmbankedBatch (ctzS j) e1 e2 (2 ^ (k * 2) - 1 - (j + 1)) (2 ^ (k * 2) + m) ∧
      toL e2 = k * 2 + 1 ∧
      ai' 0 e2 = ai' 0 e1 + (1 - ctzS j % 2) * 2 ∧
      ai' 1 e2 = ai' 1 e1 + ctzS j % 2 * 2 := by
  obtain ⟨e2, hb⟩ := embanked_batch_precond'' (k := k) Heb hl ha0 ha1
  rw [hi0] at hb
  have hS : ctzS (2 ^ (k * 2) - 1 - j - 1) = ctzS j := by
    rw [show 2 ^ (k * 2) - 1 - j - 1 = 2 ^ (k * 2) - j - 2 by omega]
    exact ctzS_sub hk0 hj
  have Hb : EmbankedBatch (ctzS j) e1 e2
      (2 ^ (k * 2) - 1 - (j + 1)) (2 ^ (k * 2) + m) := by
    have h : EmbankedBatch (ctzS (2 ^ (k * 2) - 1 - j - 1)) e1 e2
        (2 ^ (k * 2) - 1 - j - 1) (2 ^ (k * 2) + m) := hb
    rwa [hS, ← Nat.sub_add_eq] at h
  obtain ⟨Ha0, Ha1⟩ := embanked_batch_a0_a1 Hb
  exact ⟨e2, Hb, by rw [← embanked_batch_len Hb, hl], Ha0, Ha1⟩

/-- Parameterized `h₂`-increment step with `ai' 0 = 1 + a*2`, `ai' 1 = 2^(2k) + 2 + b*2`. -/
private lemma embanked_inc_even {k m j i0 a b : ℕ} {e0 e1 : S17}
    (hj : j < 2 ^ (k * 2) - 1) (hc : ctzS j % 2 = 0)
    (ha : a + 1 < 2 ^ (k * 2)) (hb : b + 1 < 2 ^ (k * 2))
    (ha0 : ai' 0 e1 = 1 + a * 2) (ha1 : ai' 1 e1 = 2 ^ (k * 2) + 2 + b * 2)
    (Heb : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + j))
    (hi0 : i0 % 2 = 1) (hl : toL e1 = k * 2 + 1) :
    ∃ e2, EmbankedBatch (ctzS j + 1) e1 e2 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (j + 1)) ∧
      (ctzS j + 1) % 2 = 1 ∧ toL e2 = k * 2 + 1 ∧
      ai' 0 e2 = 1 + a * 2 ∧ ai' 1 e2 = 2 ^ (k * 2) + 2 + (b + 1) * 2 := by
  obtain ⟨e2, Hb, hl2, h0, h1⟩ := embanked_inc_step hj
    (by clear * - ha ha0; omega) (by clear * - hb ha1; omega) Heb hi0 hl
  have hp : (ctzS j + 1) % 2 = 1 := by rw [Nat.add_mod, hc]
  rw [hp] at h0 h1
  exact ⟨e2, Hb, hp, hl2, by rw [h0, ha0]; rfl, by rw [h1, ha1]; clear * -; omega⟩

private lemma embanked_inc_odd {k m j i0 a b : ℕ} {e0 e1 : S17}
    (hj : j < 2 ^ (k * 2) - 1) (hc : ctzS j % 2 = 1)
    (ha : a + 1 < 2 ^ (k * 2)) (hb : b + 1 < 2 ^ (k * 2))
    (ha0 : ai' 0 e1 = 1 + a * 2) (ha1 : ai' 1 e1 = 2 ^ (k * 2) + 2 + b * 2)
    (Heb : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + j))
    (hi0 : i0 % 2 = 1) (hl : toL e1 = k * 2 + 1) :
    ∃ e2, EmbankedBatch (ctzS j + 1) e1 e2 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (j + 1)) ∧
      (ctzS j + 1) % 2 = 0 ∧ toL e2 = k * 2 + 1 ∧
      ai' 0 e2 = 1 + (a + 1) * 2 ∧ ai' 1 e2 = 2 ^ (k * 2) + 2 + b * 2 := by
  obtain ⟨e2, Hb, hl2, h0, h1⟩ := embanked_inc_step hj
    (by clear * - ha ha0; omega) (by clear * - hb ha1; omega) Heb hi0 hl
  have hp : (ctzS j + 1) % 2 = 0 := by rw [Nat.add_mod, hc]
  rw [hp] at h0 h1
  exact ⟨e2, Hb, hp, hl2, by rw [h0, ha0]; clear * -; omega, by rw [h1, ha1]; rfl⟩

private lemma embanked_dec_even {k j m i0 a b : ℕ} {e0 e1 : S17}
    (hk0 : 0 < k * 2) (hj : j < 2 ^ (k * 2) - 1) (hc : ctzS j % 2 = 0)
    (ha : a + 1 < 2 ^ (k * 2)) (hb : b + 1 < 2 ^ (k * 2))
    (ha0 : ai' 0 e1 = 1 + a * 2) (ha1 : ai' 1 e1 = 2 ^ (k * 2) + 2 + b * 2)
    (Heb : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - j) (2 ^ (k * 2) + m))
    (hi0 : i0 % 2 = 0) (hl : toL e1 = k * 2 + 1) :
    ∃ e2, EmbankedBatch (ctzS j) e1 e2 (2 ^ (k * 2) - 1 - (j + 1)) (2 ^ (k * 2) + m) ∧
      toL e2 = k * 2 + 1 ∧
      ai' 0 e2 = 1 + (a + 1) * 2 ∧ ai' 1 e2 = 2 ^ (k * 2) + 2 + b * 2 := by
  obtain ⟨e2, Hb, hl2, h0, h1⟩ := embanked_dec_step hk0 hj
    (by clear * - ha ha0; omega) (by clear * - hb ha1; omega) Heb hi0 hl
  rw [hc] at h0 h1
  exact ⟨e2, Hb, hl2, by rw [h0, ha0]; clear * -; omega, by rw [h1, ha1]; rfl⟩

private lemma embanked_dec_odd {k j m i0 a b : ℕ} {e0 e1 : S17}
    (hk0 : 0 < k * 2) (hj : j < 2 ^ (k * 2) - 1) (hc : ctzS j % 2 = 1)
    (ha : a + 1 < 2 ^ (k * 2)) (hb : b + 1 < 2 ^ (k * 2))
    (ha0 : ai' 0 e1 = 1 + a * 2) (ha1 : ai' 1 e1 = 2 ^ (k * 2) + 2 + b * 2)
    (Heb : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - j) (2 ^ (k * 2) + m))
    (hi0 : i0 % 2 = 0) (hl : toL e1 = k * 2 + 1) :
    ∃ e2, EmbankedBatch (ctzS j) e1 e2 (2 ^ (k * 2) - 1 - (j + 1)) (2 ^ (k * 2) + m) ∧
      toL e2 = k * 2 + 1 ∧
      ai' 0 e2 = 1 + a * 2 ∧ ai' 1 e2 = 2 ^ (k * 2) + 2 + (b + 1) * 2 := by
  obtain ⟨e2, Hb, hl2, h0, h1⟩ := embanked_dec_step hk0 hj
    (by clear * - ha ha0; omega) (by clear * - hb ha1; omega) Heb hi0 hl
  rw [hc] at h0 h1
  exact ⟨e2, Hb, hl2, by rw [h0, ha0]; rfl, by rw [h1, ha1]; clear * -; omega⟩

private lemma pos_of_add_lt_pow2 {k c : ℕ} (h : c + 2 < 2 ^ (k * 2)) : 0 < k * 2 := by
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0, pow_zero] at h
  exact Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le (c + 1))) h

/-- Proposition 4.1, 2-step case (Coq `embanked_4batch`): when
`ctzS m, ctzS (m+1)` have parities `0, 1`, four batches advance
`(h₁, h₂) = (2^2k-1-m, 2^2k+m)` to `m+2` with predictable `ai` deltas. -/
lemma embanked_4batch {k : ℕ} {m i0 : ℕ} {e0 e1 : S17}
    (hm : m + 3 < 2 ^ (k * 2))
    (hc0 : ctzS m % 2 = 0) (hc1 : ctzS (m + 1) % 2 = 1)
    (Heb1 : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + m))
    (hi0 : i0 % 2 = 1)
    (hl1 : toL e1 = k * 2 + 1)
    (ha10 : ai' 0 e1 = 1 + m * 2)
    (ha11 : ai' 1 e1 = 2 ^ (k * 2) + 2 + m * 2) :
    ∃ e2 i2 e3 i3 e4 i4 e5 i5,
      EmbankedBatch i2 e1 e2 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (m + 1)) ∧
      EmbankedBatch i3 e2 e3 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (m + 2)) ∧
      EmbankedBatch i4 e3 e4 (2 ^ (k * 2) - 1 - (m + 1)) (2 ^ (k * 2) + (m + 2)) ∧
      EmbankedBatch i5 e4 e5 (2 ^ (k * 2) - 1 - (m + 2)) (2 ^ (k * 2) + (m + 2)) ∧
      i5 % 2 = 1 ∧ toL e5 = k * 2 + 1 ∧
      ai' 0 e5 = 1 + (m + 2) * 2 ∧ ai' 1 e5 = 2 ^ (k * 2) + 2 + (m + 2) * 2 ∧
      (∀ i, ai i e5 + 2 * (m / 2 ^ i) = ai i e1 + 2 * ((m + 2) / 2 ^ i)) := by
  have hk0 : 0 < k * 2 := pos_of_add_lt_pow2 (Nat.lt_of_succ_lt hm)
  have hm2 : m + 2 < 2 ^ (k * 2) := Nat.lt_of_succ_lt hm
  have hm1 : m + 1 < 2 ^ (k * 2) := Nat.lt_of_succ_lt hm2
  have hmj1 : m + 1 < 2 ^ (k * 2) - 1 := Nat.lt_sub_of_add_lt hm2
  have hmj0 : m < 2 ^ (k * 2) - 1 := Nat.lt_of_succ_lt hmj1
  obtain ⟨e2, Hb2, hi2, hl2, Ha20, Ha21⟩ := embanked_inc_even hmj0 hc0 hm1 hm1 ha10 ha11 Heb1 hi0 hl1
  obtain ⟨e3, Hb3, hi3, hl3, Ha30, Ha31⟩ := embanked_inc_odd hmj1 hc1 hm1 hm2 Ha20 Ha21 Hb2 hi2 hl2
  obtain ⟨e4, Hb4, hl4, Ha40, Ha41⟩ := embanked_dec_even hk0 hmj0 hc0 hm2 hm2 Ha30 Ha31 Hb3 hi3 hl3
  obtain ⟨e5, Hb5, hl5, Ha50, Ha51⟩ := embanked_dec_odd hk0 hmj1 hc1 hm hm2 Ha40 Ha41 Hb4 hc0 hl4
  refine ⟨e2, _, e3, _, e4, _, e5, _, Hb2, Hb3, Hb4, Hb5, hc1, hl5, Ha50, Ha51, fun i => ?_⟩
  have p0 := add2s_pair_sum (i := i) (embanked_batch_Add2s Hb2) (embanked_batch_Add2s Hb4)
  have p1 := add2s_pair_sum (i := i) (embanked_batch_Add2s Hb3) (embanked_batch_Add2s Hb5)
  rw [show m + 1 + 1 = m + 2 from rfl] at p1
  clear * - p0 p1; omega

/-- Proposition 4.1, 4-step case (Coq `embanked_8batch`): parities
`0,0,0,1` for `ctzS m … ctzS (m+3)` give eight batches advancing by `m+4`. -/
lemma embanked_8batch {k : ℕ} {m i0 : ℕ} {e0 e1 : S17}
    (hm : m + 5 < 2 ^ (k * 2))
    (hc0 : ctzS m % 2 = 0) (hc1 : ctzS (m + 1) % 2 = 0)
    (hc2 : ctzS (m + 2) % 2 = 0) (hc3 : ctzS (m + 3) % 2 = 1)
    (Heb1 : EmbankedBatch i0 e0 e1 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + m))
    (hi0 : i0 % 2 = 1)
    (hl1 : toL e1 = k * 2 + 1)
    (ha10 : ai' 0 e1 = 1 + m * 2)
    (ha11 : ai' 1 e1 = 2 ^ (k * 2) + 2 + m * 2) :
    ∃ e2 i2 e3 i3 e4 i4 e5 i5 e6 i6 e7 i7 e8 i8 e9 i9,
      EmbankedBatch i2 e1 e2 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (m + 1)) ∧
      EmbankedBatch i3 e2 e3 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (m + 2)) ∧
      EmbankedBatch i4 e3 e4 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (m + 3)) ∧
      EmbankedBatch i5 e4 e5 (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + (m + 4)) ∧
      EmbankedBatch i6 e5 e6 (2 ^ (k * 2) - 1 - (m + 1)) (2 ^ (k * 2) + (m + 4)) ∧
      EmbankedBatch i7 e6 e7 (2 ^ (k * 2) - 1 - (m + 2)) (2 ^ (k * 2) + (m + 4)) ∧
      EmbankedBatch i8 e7 e8 (2 ^ (k * 2) - 1 - (m + 3)) (2 ^ (k * 2) + (m + 4)) ∧
      EmbankedBatch i9 e8 e9 (2 ^ (k * 2) - 1 - (m + 4)) (2 ^ (k * 2) + (m + 4)) ∧
      i9 % 2 = 1 ∧ toL e9 = k * 2 + 1 ∧
      ai' 0 e9 = 1 + (m + 4) * 2 ∧ ai' 1 e9 = 2 ^ (k * 2) + 2 + (m + 4) * 2 ∧
      (∀ i, ai i e9 + 2 * (m / 2 ^ i) = ai i e1 + 2 * ((m + 4) / 2 ^ i)) := by
  have hm4 : m + 4 < 2 ^ (k * 2) := Nat.lt_of_succ_lt hm
  have hm3 : m + 3 < 2 ^ (k * 2) := Nat.lt_of_succ_lt hm4
  have hm2 : m + 2 < 2 ^ (k * 2) := Nat.lt_of_succ_lt hm3
  have hm1 : m + 1 < 2 ^ (k * 2) := Nat.lt_of_succ_lt hm2
  have hk0 : 0 < k * 2 := pos_of_add_lt_pow2 hm2
  have hmj3 : m + 3 < 2 ^ (k * 2) - 1 := Nat.lt_sub_of_add_lt hm4
  have hmj2 : m + 2 < 2 ^ (k * 2) - 1 := Nat.lt_of_succ_lt hmj3
  have hmj1 : m + 1 < 2 ^ (k * 2) - 1 := Nat.lt_of_succ_lt hmj2
  have hmj0 : m < 2 ^ (k * 2) - 1 := Nat.lt_of_succ_lt hmj1
  obtain ⟨e2, Hb2, hi2, hl2, Ha20, Ha21⟩ := embanked_inc_even hmj0 hc0 hm1 hm1 ha10 ha11 Heb1 hi0 hl1
  obtain ⟨e3, Hb3, hi3, hl3, Ha30, Ha31⟩ := embanked_inc_even hmj1 hc1 hm1 hm2 Ha20 Ha21 Hb2 hi2 hl2
  obtain ⟨e4, Hb4, hi4, hl4, Ha40, Ha41⟩ := embanked_inc_even hmj2 hc2 hm1 hm3 Ha30 Ha31 Hb3 hi3 hl3
  obtain ⟨e5, Hb5, hi5, hl5, Ha50, Ha51⟩ := embanked_inc_odd hmj3 hc3 hm1 hm4 Ha40 Ha41 Hb4 hi4 hl4
  obtain ⟨e6, Hb6, hl6, Ha60, Ha61⟩ := embanked_dec_even hk0 hmj0 hc0 hm2 hm4 Ha50 Ha51 Hb5 hi5 hl5
  obtain ⟨e7, Hb7, hl7, Ha70, Ha71⟩ := embanked_dec_even hk0 hmj1 hc1 hm3 hm4 Ha60 Ha61 Hb6 hc0 hl6
  obtain ⟨e8, Hb8, hl8, Ha80, Ha81⟩ := embanked_dec_even hk0 hmj2 hc2 hm4 hm4 Ha70 Ha71 Hb7 hc1 hl7
  obtain ⟨e9, Hb9, hl9, Ha90, Ha91⟩ := embanked_dec_odd hk0 hmj3 hc3 hm hm4 Ha80 Ha81 Hb8 hc2 hl8
  refine ⟨e2, _, e3, _, e4, _, e5, _, e6, _, e7, _, e8, _, e9, _,
    Hb2, Hb3, Hb4, Hb5, Hb6, Hb7, Hb8, Hb9, hc3, hl9, Ha90, Ha91, fun i => ?_⟩
  have p0 := add2s_pair_sum (i := i) (embanked_batch_Add2s Hb2) (embanked_batch_Add2s Hb6)
  have p1 := add2s_pair_sum (i := i) (embanked_batch_Add2s Hb3) (embanked_batch_Add2s Hb7)
  have p2 := add2s_pair_sum (i := i) (embanked_batch_Add2s Hb4) (embanked_batch_Add2s Hb8)
  have p3 := add2s_pair_sum (i := i) (embanked_batch_Add2s Hb5) (embanked_batch_Add2s Hb9)
  rw [show m + 1 + 1 = m + 2 from rfl] at p1
  rw [show m + 2 + 1 = m + 3 from rfl] at p2
  rw [show m + 3 + 1 = m + 4 from rfl] at p3
  clear * - p0 p1 p2 p3; omega

/-! ### `ctzS` parity patterns and the chain structure (Coq lines 5097–5255) -/

/-- Coq `ctzS_chain`: the positions reachable by 2- and 4-jumps. -/
inductive CtzSChain : ℕ → Prop
  | zero : CtzSChain 0
  | s2 {n : ℕ} : CtzSChain n → ctzS n % 2 = 0 → ctzS (n + 1) % 2 = 1 →
      CtzSChain (n + 2)
  | s4 {n : ℕ} : CtzSChain n → ctzS n % 2 = 0 → ctzS (n + 1) % 2 = 0 →
      ctzS (n + 2) % 2 = 0 → ctzS (n + 3) % 2 = 1 → CtzSChain (n + 4)

lemma ctzS_even_0 {n : ℕ} (h : n % 2 = 0) : ctzS n = 0 :=
  (ctzS_spec n 0).2 (by simpa using h)

lemma ctzS_mod4eq1 {n : ℕ} (h : n % 4 = 1) : ctzS n = 1 :=
  (ctzS_spec n 1).2 (by omega)

lemma ctzS_odd_odd {n : ℕ} (h : ctzS n % 2 = 1) : n % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · simp [ctzS_even_0 h0] at h
  · exact h0

/-- Coq `ctzS_chain_spec` (via mod-4 analysis, simpler than the original). -/
lemma ctzS_chain_spec : ∀ {n : ℕ}, ctzS n % 2 = 1 → CtzSChain (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    have hodd : n % 2 = 1 := ctzS_odd_odd h
    match n with
    | 0 => cases hodd
    | 1 => exact CtzSChain.s2 CtzSChain.zero (by rw [ctzS_even_0 rfl]) h
    | m + 2 =>
      by_cases hpar : ctzS m % 2 = 1
      · exact CtzSChain.s2 (ih m (by clear * -; omega) hpar)
          (by rw [ctzS_even_0 (by clear * - hodd; omega)]) h
      · have hpar0 : ctzS m % 2 = 0 := by clear * - hpar; omega
        have hm4 : m % 4 = 3 := by
          rcases (by clear * - hodd; omega : m % 4 = 1 ∨ m % 4 = 3) with h4 | h4
          · rw [ctzS_mod4eq1 h4] at hpar0; cases hpar0
          · exact h4
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by clear * - hm4; omega⟩
        have hc' : ctzS (m' + 1) % 2 = 1 := by rw [ctzS_mod4eq1 (by clear * - hm4; omega)]
        exact CtzSChain.s4 (ih (m' + 1) (by clear * -; omega) hc')
          (by rw [ctzS_even_0 (by clear * - hm4; omega)])
          hpar0
          (by rw [ctzS_even_0 (by clear * - hm4; omega)])
          h

/-- Coq `N'steps`: a nonempty run of embanked batches with tracked `(h₁, h₂)`. -/
inductive NSteps : S17 → ℕ → ℕ → S17 → ℕ → ℕ → Prop
  | refl {i : ℕ} {e ne : S17} {h1 h2 : ℕ} :
      EmbankedBatch i e ne h1 h2 → NSteps ne h1 h2 ne h1 h2
  | step {i : ℕ} {e ne nne : S17} {h1 h2 h1a h2a h1b h2b : ℕ} :
      NSteps e h1 h2 ne h1a h2a → EmbankedBatch i ne nne h1b h2b →
      NSteps e h1 h2 nne h1b h2b

/-- Coq `embanked_batches` (Propositions 4.2/4.3): sweep `m` along a
`ctzS`-chain. -/
lemma embanked_batches {k : ℕ} {Sk : S17} (HBase : BaseS k Sk) (hk : k ≠ 0)
    {m : ℕ} (hm : m < 2 ^ (k * 2) - 1) (hcc : CtzSChain m) :
    ∃ e ne,
      NSteps e (2 ^ (k * 2) - 1) (2 ^ (k * 2)) ne
        (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + m) ∧
      EmbankedBatch (k * 2 + 1) Sk e (2 ^ (k * 2) - 1) (2 ^ (k * 2)) ∧
      Add2s (k * 2 + 1) Sk e ∧
      (∃ e' i', EmbankedBatch i' e' ne (2 ^ (k * 2) - 1 - m) (2 ^ (k * 2) + m) ∧
        i' % 2 = 1) ∧
      toL ne = k * 2 + 1 ∧ ai' 0 ne = 1 + m * 2 ∧
      ai' 1 ne = 2 ^ (k * 2) + 2 + m * 2 ∧
      (∀ i, ai i ne = ai i e + 2 * (m / 2 ^ i)) := by
  induction hcc with
  | zero =>
      obtain ⟨e, Heb, hl, ha0, ha1, hadd2s⟩ := Base_embanked_batch hk HBase
      have Heb' : EmbankedBatch (k * 2 + 1) Sk e
          (2 ^ (k * 2) - 1 - 0) (2 ^ (k * 2) + 0) := by
        rwa [Nat.sub_zero, Nat.add_zero]
      exact ⟨e, e, NSteps.refl Heb', Heb, hadd2s,
        ⟨Sk, k * 2 + 1, Heb', mul2_add1_mod2 k⟩, hl, ha0, ha1, fun i => by simp⟩
  | @s2 n _ hc0 hc1 ih =>
      obtain ⟨e, ne, HN, Heb0, Hadd2s0, ⟨e', i', Heb', Hi'⟩, hl, ha0, ha1, Ha⟩ :=
        ih (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hm))
      obtain ⟨e2, _, e3, _, e4, _, e5, i5, Heb2, Heb3, Heb4, Heb5, Hi5, Hl5,
        Ha50, Ha51, Ha5⟩ :=
        embanked_4batch (by clear * - hm; omega) hc0 hc1 Heb' Hi' hl ha0 ha1
      refine ⟨e, e5, (((HN.step Heb2).step Heb3).step Heb4).step Heb5,
        Heb0, Hadd2s0, ⟨e4, i5, Heb5, Hi5⟩, Hl5, Ha50, Ha51, fun i => ?_⟩
      have h1 := Ha i; have h2 := Ha5 i; clear * - h1 h2; omega
  | @s4 n _ hc0 hc1 hc2 hc3 ih =>
      obtain ⟨e, ne, HN, Heb0, Hadd2s0, ⟨e', i', Heb', Hi'⟩, hl, ha0, ha1, Ha⟩ :=
        ih (by clear * - hm; omega)
      obtain ⟨e2, _, e3, _, e4, _, e5, _, e6, _, e7, _, e8, _, e9, i9,
        Heb2, Heb3, Heb4, Heb5, Heb6, Heb7, Heb8, Heb9, Hi9, Hl9, Ha90, Ha91,
        Ha9⟩ :=
        embanked_8batch (by clear * - hm; omega) hc0 hc1 hc2 hc3 Heb' Hi' hl ha0 ha1
      refine ⟨e, e9,
        (((((((HN.step Heb2).step Heb3).step Heb4).step Heb5).step
          Heb6).step Heb7).step Heb8).step Heb9,
        Heb0, Hadd2s0, ⟨e8, i9, Heb9, Hi9⟩, Hl9, Ha90, Ha91, fun i => ?_⟩
      have h1 := Ha i; have h2 := Ha9 i; clear * - h1 h2; omega

/-- Coq `pow22k_lower_bound`. -/
lemma pow22k_lower_bound {k : ℕ} (hk : k ≠ 0) : 4 ≤ 2 ^ (k * 2) :=
  Nat.pow_le_pow_right (i := 2) Nat.zero_lt_two (by omega)

/-- Coq `Sk_to_E'` (Corollary 4.2): sweep all the way to `m = 2^2k - 2`. -/
lemma Sk_to_E' {k : ℕ} {Sk : S17} (HBase : BaseS k Sk) (hk : k ≠ 0) :
    ∃ e ne,
      NSteps e (2 ^ (k * 2) - 1) (2 ^ (k * 2)) ne 1 (2 ^ (k * 2) * 2 - 2) ∧
      EmbankedBatch (k * 2 + 1) Sk e (2 ^ (k * 2) - 1) (2 ^ (k * 2)) ∧
      Add2s (k * 2 + 1) Sk e ∧
      (∃ e' i', EmbankedBatch i' e' ne 1 (2 ^ (k * 2) * 2 - 2) ∧ i' % 2 = 1) ∧
      toL ne = k * 2 + 1 ∧ ai' 0 ne = 2 ^ (k * 2) * 2 - 3 ∧
      ai' 1 ne = 2 ^ (k * 2) * 3 - 2 ∧
      (∀ i, ai i ne = ai i e + 2 * ((2 ^ (k * 2) - 2) / 2 ^ i)) := by
  have hp4 := pow22k_lower_bound hk
  have hchain : CtzSChain (2 ^ (k * 2) - 2) := by
    rw [show 2 ^ (k * 2) - 2 = (2 ^ (k * 2) - 3) + 1 by clear * - hp4; omega]
    apply ctzS_chain_spec
    have hsub : ctzS (2 ^ (k * 2) - 1 - 2) = ctzS 1 :=
      ctzS_sub (by clear * - hk; omega) (by clear * - hp4; omega)
    rw [show 2 ^ (k * 2) - 3 = 2 ^ (k * 2) - 1 - 2 by clear * -; omega, hsub, ctzS_mod4eq1 rfl]
  obtain ⟨e, ne, HN, Heb0, Hadd2s0, ⟨e', i', Heb', Hi'⟩, hl, ha0, ha1, Ha⟩ :=
    embanked_batches HBase hk (m := 2 ^ (k * 2) - 2) (by clear * - hp4; omega) hchain
  rw [show 2 ^ (k * 2) - 1 - (2 ^ (k * 2) - 2) = 1 by clear * - hp4; omega,
    show 2 ^ (k * 2) + (2 ^ (k * 2) - 2) = 2 ^ (k * 2) * 2 - 2 by clear * - hp4; omega] at HN Heb'
  exact ⟨e, ne, HN, Heb0, Hadd2s0, ⟨e', i', Heb', Hi'⟩, hl,
    by clear * - ha0 hp4; omega, by clear * - ha1 hp4; omega, Ha⟩

/-- Coq `pow2sub_div_pow2`. -/
lemma pow2sub_div_pow2 {i j c : ℕ} (hj : j ≤ i) (hc1 : 0 < c) (hc2 : c ≤ 2 ^ j) :
    (2 ^ i - c) / 2 ^ j = 2 ^ (i - j) - 1 := by
  have hpj : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpij : 0 < 2 ^ (i - j) := Nat.two_pow_pos _
  have hsplit : (2:ℕ) ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  have hmulsub : (2:ℕ) ^ j * (2 ^ (i - j) - 1) = 2 ^ j * 2 ^ (i - j) - 2 ^ j := by
    rw [Nat.mul_sub, Nat.mul_one]
  have hAK : (2:ℕ) ^ j ≤ 2 ^ j * 2 ^ (i - j) := Nat.le_mul_of_pos_right _ hpij
  rw [show (2:ℕ) ^ i - c = 2 ^ j * (2 ^ (i - j) - 1) + (2 ^ j - c) by clear * - hsplit hmulsub hAK hc2; omega,
    Nat.mul_add_div hpj, Nat.div_eq_of_lt (by clear * - hc1 hpj; omega), Nat.add_zero]

/-- Coq `pow2sub2_div_pow2`. -/
lemma pow2sub2_div_pow2 {i j : ℕ} (hj : j ≤ i) (h1 : 1 ≤ j) :
    (2 ^ i - 2) / 2 ^ j = 2 ^ (i - j) - 1 :=
  pow2sub_div_pow2 hj Nat.zero_lt_two (Nat.pow_le_pow_right Nat.zero_lt_two h1)

/-- Coq `Sk_to_E''`: one more batch reaches `(1, 2^(2k+1) - 1)` with fully
computed digit profile. -/
lemma Sk_to_E'' {k : ℕ} {Sk : S17} (HBase : BaseS k Sk) (hk : k ≠ 0) :
    ∃ e ne,
      NSteps e (2 ^ (k * 2) - 1) (2 ^ (k * 2)) ne 1 (2 ^ (k * 2) * 2 - 2) ∧
      EmbankedBatch (k * 2 + 1) Sk e (2 ^ (k * 2) - 1) (2 ^ (k * 2)) ∧
      Add2s (k * 2 + 1) Sk e ∧
      (∀ i, ai i ne = ai i e + 2 * ((2 ^ (k * 2) - 2) / 2 ^ i)) ∧
      ∃ n'ne,
        EmbankedBatch 1 ne n'ne 1 (2 ^ (k * 2) * 2 - 1) ∧
        toL n'ne = k * 2 + 1 ∧
        ai' 0 n'ne = 2 ^ (k * 2) * 2 - 3 ∧
        ai' 1 n'ne = 2 ^ (k * 2) * 3 ∧
        (∀ i, 2 ≤ i → i ≤ k * 2 →
          ai' i n'ne = 2 ^ (k * 2 + 1 - i) * 3 - (1 - i % 2) * 2) ∧
        ai' (k * 2 + 1) n'ne = 2 := by
  have hp4 := pow22k_lower_bound hk
  obtain ⟨e, ne, HN, Heb0, Hadd2s0, ⟨e', i', Heb', Hi'⟩, hl, ha0, ha1, Ha⟩ :=
    Sk_to_E' HBase hk
  obtain ⟨n'ne, Heb⟩ := embanked_batch_precond'' (k := k) Heb' hl
    (by clear * - ha0 hp4; omega) (by clear * - ha1 hp4; omega)
  rw [Hi'] at Heb
  have hctz : ctzS (2 ^ (k * 2) * 2 - 2) = 0 := by
    rw [← pow_succ, show 2 ^ (k * 2 + 1) - 2 = 2 ^ (k * 2 + 1) - 0 - 2 from rfl,
      ctzS_sub (Nat.succ_pos _) (by
        have : 2 ^ (k * 2) * 2 = 2 ^ (k * 2 + 1) := (pow_succ 2 _).symm
        clear * - hp4 this; omega)]
    exact ctzS_even_0 rfl
  have HebF : EmbankedBatch 1 ne n'ne 1 (2 ^ (k * 2) * 2 - 1) := by
    have h : EmbankedBatch (ctzS (2 ^ (k * 2) * 2 - 2) + 1) ne n'ne 1
        (2 ^ (k * 2) * 2 - 2 + 1) := Heb
    rwa [hctz, show 2 ^ (k * 2) * 2 - 2 + 1 = 2 ^ (k * 2) * 2 - 1 by clear * - hp4; omega] at h
  obtain ⟨Ha0', Ha1'⟩ := embanked_batch_a0_a1 HebF
  simp only [show (1:ℕ) % 2 = 1 from rfl] at Ha0' Ha1'
  obtain ⟨_, hba, _⟩ := baseS_inv HBase
  refine ⟨e, ne, HN, Heb0, Hadd2s0, Ha, n'ne, HebF,
    by rw [← embanked_batch_len HebF, hl],
    by clear * - Ha0' ha0; omega, by clear * - Ha1' ha1 hp4; omega, ?_, ?_⟩
  · intro i h2i hik
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by clear * - h2i; omega⟩
    have hAdd1 := add2s_inv (embanked_batch_Add2s HebF) (j + 2)
    rw [ite_eq_right (by clear * -; omega)] at hAdd1
    have hAdd0 := add2s_inv Hadd2s0 (j + 2)
    have hai := Ha (j + 1)
    rw [pow2sub2_div_pow2 (by clear * - hik; omega) (Nat.succ_pos j)] at hai
    have hb := hba (j + 1)
    rw [ite_eq_left (by clear * - hik; omega)] at hb
    simp only [ai'] at hAdd1 hAdd0 ⊢
    rw [hb] at hAdd0
    rw [show k * 2 - j.succ = k * 2 - (j + 1) from rfl] at hai
    have hpow : 0 < 2 ^ (k * 2 - (j + 1)) := Nat.two_pow_pos _
    rw [show k * 2 + 1 - (j + 2) = k * 2 - (j + 1) by clear * -; omega]
    clear * - hAdd1 hAdd0 hai hpow hik
    split_ifs at hAdd0 <;> omega
  · have hAdd1 := add2s_inv (embanked_batch_Add2s HebF) (k * 2 + 1)
    rw [ite_eq_right (by clear * - hk; omega)] at hAdd1
    have hAdd0 := add2s_inv Hadd2s0 (k * 2 + 1)
    rw [ite_eq_left ⟨le_rfl, rfl⟩] at hAdd0
    have hai := Ha (k * 2)
    rw [Nat.div_eq_of_lt (by clear * - hp4; omega)] at hai
    have hb := hba (k * 2)
    rw [ite_eq_right (Nat.lt_irrefl _)] at hb
    simp only [ai'] at hAdd1 hAdd0 ⊢
    rw [hb] at hAdd0
    clear * - hAdd1 hAdd0 hai; omega

/-- Coq `ai_out_of_bound_0`. -/
lemma ai_out_of_bound {i : ℕ} {s : S17} (h : toL s ≤ i) : ai i s = 0 := by
  rcases s with ⟨x, xs⟩
  exact List.getD_eq_default _ _ (by simpa [toL_def] using h)

/-- Coq `ZIHIO`: the overflow chain that grows the counter to `2k+3` digits. -/
inductive ZIHIO (k : ℕ) : S17 → S17 → Prop
  | intro (n1 n2 : ℕ) (s1 s2 s3 s4 s5 s6 : S17)
      (Z12 : Zero s1 s2) (I23 : Increments n1 s2 s3) (H34 : Halve s3 s4)
      (I45 : Increments (n2 + 1) s4 s5) (O56 : Overflow s5 s6)
      (hwf6 : WF1 s6) (hs6 : toS s6 = false) (hn6 : toN s6 = 0)
      (hl6 : toL s6 = k * 2 + 3) (ha60 : s6.1 = 1)
      (ha61 : ai 0 s6 = 2 ^ (k * 2 + 2) - 4)
      (ha6 : ∀ i, 2 ≤ i → i ≤ k * 2 + 2 →
        ai' i s6 = 2 ^ (k * 2 + 3 - i) - i % 2 * 2)
      (ha6last : ai' (k * 2 + 3) s6 = 0) :
      ZIHIO k s1 s6

/-- Isolated digit-profile verification for `E''_Overflow` (minimal context for fast checking). -/
private lemma e''_overflow_digits {k : ℕ} (hk : k ≠ 0) {s1 s2 s3 s4 s5 s6 : S17}
    (hl1' : toL s1 = k * 2 + 1)
    (ha1 : ∀ i, 2 ≤ i → i ≤ k * 2 →
      ai' i s1 = 2 ^ (k * 2 + 1 - i) * 3 - (1 - i % 2) * 2)
    (ha1' : ai (k * 2) s1 = 2)
    (ha2 : ∀ i, ai i s1 + (if i = k * 2 then 1 else 0) = ai i s2)
    (ha3 : ∀ i, ai i s2 + divpow2r (2 ^ (k * 2 + 1) - 1) i = ai i s3 + divpow2r 3 i)
    (ha4 : ∀ i, ai i s4 = ai (i + 1) s3)
    (ha5 : ∀ i, ai i s5 + divpow2r 1 i = ai i s4 + divpow2r (2 ^ (k * 2 + 2) - 1) i)
    (ha6 : ∀ i, ai i s5 + (if i = k * 2 + 1 then 1 else 0) = ai i s6) :
    ai 0 s6 = 2 ^ (k * 2 + 2) - 4 ∧
    (∀ i, 2 ≤ i → i ≤ k * 2 + 2 → ai' i s6 = 2 ^ (k * 2 + 3 - i) - i % 2 * 2) ∧
    ai' (k * 2 + 3) s6 = 0 := by
  have hk2 : 2 ≤ k * 2 := by clear * - hk; omega
  have hdp1 : ∀ j, 1 ≤ j → divpow2r 1 j = 0 := fun j hj =>
    divpow2r_small (Nat.lt_of_lt_of_le Nat.one_lt_two (Nat.pow_le_pow_right Nat.zero_lt_two hj))
  have hdp3 : ∀ j, 2 ≤ j → divpow2r 3 j = 0 := fun j hj =>
    divpow2r_small (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right Nat.zero_lt_two hj))
  have hstep : ∀ u, ai u s6 + divpow2r 3 (u + 1) + divpow2r 1 u =
      ai (u + 1) s1 + (if u + 1 = k * 2 then 1 else 0) + divpow2r (2 ^ (k * 2 + 1) - 1) (u + 1) +
        divpow2r (2 ^ (k * 2 + 2) - 1) u + (if u = k * 2 + 1 then 1 else 0) := by
    intro u
    have h6 := ha6 u; have h5 := ha5 u; have h4 := ha4 u
    have h3 := ha3 (u + 1); have h2 := ha2 (u + 1)
    clear * - h6 h5 h4 h3 h2; omega
  refine ⟨?_, ?_, ?_⟩
  · -- `ai 0 s6 = 2^(2k+2) - 4`
    have hs := hstep 0
    have h1 := ha1 2 le_rfl hk2
    simp only [ai'] at h1
    rw [Nat.zero_add, divpow2r_pow2sub1 1 (k * 2 + 1) (by clear * - hk2; omega),
      divpow2r_pow2sub1 0 (k * 2 + 2) (Nat.succ_pos _),
      divpow2r_zero, show divpow2r 3 1 = 1 from rfl,
      ite_eq_right (by clear * - hk2; omega), ite_eq_right (Nat.zero_ne_add_one _),
      show k * 2 + 1 - 2 = k * 2 - 1 by clear * -; omega,
      show k * 2 + 2 - 1 = k * 2 + 1 from rfl] at hs
    rw [show k * 2 + 1 - 2 = k * 2 - 1 by clear * -; omega] at h1
    have hp1 : 2 ^ (k * 2 + 1) = 4 * 2 ^ (k * 2 - 1) := by
      rw [show k * 2 + 1 = (k * 2 - 1) + 2 by clear * - hk2; omega, pow_add,
        show (2:ℕ) ^ 2 = 4 from rfl]; exact Nat.mul_comm _ 4
    have hp2 : 2 ^ (k * 2 + 2) = 8 * 2 ^ (k * 2 - 1) := by
      rw [show k * 2 + 2 = (k * 2 - 1) + 3 by clear * - hk2; omega, pow_add,
        show (2:ℕ) ^ 3 = 8 from rfl]; exact Nat.mul_comm _ 8
    have hpos := Nat.two_pow_pos (k * 2 - 1)
    clear * - hs h1 hp1 hp2 hpos; omega
  · -- interior digits `2 ≤ i ≤ 2k + 2`
    intro t h2t htk
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by clear * - h2t; omega⟩
    have hu1 : 1 ≤ u := by clear * - h2t; omega
    have hs := hstep u
    rw [hdp1 u hu1, hdp3 (u + 1) h2t, divpow2r_pow2sub1 u (k * 2 + 2) htk] at hs
    simp only [ai']
    rcases (by clear * - htk; omega :
        u + 2 ≤ k * 2 ∨ u + 1 = k * 2 ∨ u = k * 2 ∨ u = k * 2 + 1) with hc | hc | hc | hc
    · rw [divpow2r_pow2sub1 (u + 1) (k * 2 + 1) (by clear * - hc; omega),
        ite_eq_right (by clear * - hc; omega), ite_eq_right (by clear * - hc; omega)] at hs
      have h1 := ha1 (u + 2) (by clear * - hu1; omega) hc
      simp only [ai'] at h1
      rw [show k * 2 + 1 - (u + 2) = k * 2 - 1 - u by clear * -; omega] at h1 hs
      rw [show k * 2 + 2 - (u + 1) = k * 2 + 1 - u by clear * -; omega] at hs
      rw [show k * 2 + 3 - (u + 1) = k * 2 + 2 - u by clear * -; omega]
      have hq1 : 2 ^ (k * 2 + 1 - u) = 4 * 2 ^ (k * 2 - 1 - u) := by
        rw [show k * 2 + 1 - u = (k * 2 - 1 - u) + 2 by clear * - hc; omega, pow_add,
          show (2:ℕ) ^ 2 = 4 from rfl]; exact Nat.mul_comm _ 4
      have hq2 : 2 ^ (k * 2 + 2 - u) = 8 * 2 ^ (k * 2 - 1 - u) := by
        rw [show k * 2 + 2 - u = (k * 2 - 1 - u) + 3 by clear * - hc; omega, pow_add,
          show (2:ℕ) ^ 3 = 8 from rfl]; exact Nat.mul_comm _ 8
      have hpos := Nat.two_pow_pos (k * 2 - 1 - u)
      clear * - hs h1 hq1 hq2 hpos; omega
    · rw [hc, divpow2r_pow2sub1 (k * 2) (k * 2 + 1) le_rfl,
        Nat.sub_self, pow_zero, ite_eq_left rfl,
        ite_eq_right (by clear * - hc; omega), ha1',
        show k * 2 + 2 - k * 2 = 2 by clear * -; omega] at hs
      rw [show k * 2 + 3 - (u + 1) = 3 by clear * - hc; omega,
        show (u + 1) % 2 = 0 by rw [hc]; exact mul2_mod2 k]
      clear * - hs; omega
    · subst hc
      have h0 : ai (k * 2 + 1) s1 = 0 := ai_out_of_bound (hl1' ▸ le_rfl)
      rw [divpow2r_pow2sub1_small le_rfl, ite_eq_right (Nat.succ_ne_self _),
        ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)), h0,
        show k * 2 + 2 - (k * 2 + 1) = 1 by clear * -; omega, pow_one] at hs
      rw [show k * 2 + 3 - (k * 2 + 1) = 2 by clear * -; omega, mul2_add1_mod2]
      clear * - hs; omega
    · subst hc
      have h0 : ai (k * 2 + 1 + 1) s1 = 0 := ai_out_of_bound (hl1' ▸ Nat.le_succ _)
      rw [divpow2r_pow2sub1_small (Nat.le_succ _),
        ite_eq_right (by clear * -; omega), ite_eq_left rfl, h0,
        Nat.sub_self, pow_zero] at hs
      rw [show k * 2 + 3 - (k * 2 + 2) = 1 by clear * -; omega, pow_one,
        show (k * 2 + 2) % 2 = 0 by rw [show k * 2 + 2 = (k + 1) * 2 by clear * -; omega]; exact mul2_mod2 _]
      clear * - hs; omega
  · -- top digit `ai' (2k + 3) s6 = 0`
    have hs := hstep (k * 2 + 2)
    have h0 : ai (k * 2 + 2 + 1) s1 = 0 := ai_out_of_bound (hl1' ▸ by clear * -; omega)
    rw [divpow2r_pow2sub1_small (by clear * -; omega : k * 2 + 1 ≤ k * 2 + 2 + 1),
      divpow2r_pow2sub1_small le_rfl,
      hdp1 _ (Nat.succ_pos _), hdp3 _ (by clear * -; omega),
      ite_eq_right (by clear * -; omega), ite_eq_right (Nat.succ_ne_self _), h0] at hs
    simp only [ai']
    clear * - hs; omega

/-- Coq `E''_Overflow`: from the `Sk_to_E''` profile the overflow chain fires. -/
lemma E''_Overflow {k : ℕ} (hk : k ≠ 0) {s1 : S17}
    (Heb : ∃ s0, EmbankedBatch 1 s0 s1 1 (2 ^ (k * 2) * 2 - 1))
    (hl1' : toL s1 = k * 2 + 1)
    (ha10 : ai' 0 s1 = 2 ^ (k * 2) * 2 - 3)
    (ha11 : ai' 1 s1 = 2 ^ (k * 2) * 3)
    (ha1 : ∀ i, 2 ≤ i → i ≤ k * 2 →
      ai' i s1 = 2 ^ (k * 2 + 1 - i) * 3 - (1 - i % 2) * 2)
    (ha1' : ai' (k * 2 + 1) s1 = 2) :
    ∃ s6, ZIHIO k s1 s6 := by
  have hp4 := pow22k_lower_bound hk
  have hpks : (2:ℕ) ^ (k * 2 + 1) = 2 ^ (k * 2) + 2 ^ (k * 2) := two_pow_succ' _
  have hpks2 : (2:ℕ) ^ (k * 2 + 2) = 2 ^ (k * 2 + 1) + 2 ^ (k * 2 + 1) := two_pow_succ' _
  obtain ⟨s0, Heb⟩ := Heb
  obtain ⟨hwf1, hs1, hn1, hl1, _⟩ := embanked_batch_postcond Heb
  simp only [ai'] at ha10 ha11 ha1'
  -- Zero
  obtain ⟨s2, Z12, hwf2⟩ := Zero_precond hwf1 hs1 hn1
  have hs2 := Zero_sgn Z12
  have hn2 := Zero_n Z12; rw [hl1'] at hn2
  have hl2 := Zero_len Z12; rw [hl1'] at hl2
  have ha20 := Zero_a0 Z12
  have ha21 := Zero_a1 Z12 hl1
  have ha2 := Zero_a Z12; rw [hl1', Nat.add_sub_cancel] at ha2
  -- Increments (dec) by fst s2
  obtain ⟨s3, I23, hwf3⟩ := Increments_dec_precond2 s2.1 hwf2 hs2
    (by clear * - hn2 ha20 ha10 hpks hp4; omega) (le_refl _)
  have hs3 := Increments_sgn I23
  have hn3 := Increments_n I23
  have hl3 := Increments_len I23
  have ha30 := Increments_a0 I23
  have ha3 := Increments_a I23
  rw [hs2, ite_eq_right Bool.false_ne_true] at hn3 ha30 ha3
  have ha30_0 : s3.1 = 0 := by clear * - ha30 hn3; omega
  have hn3' : toN s3 = 3 := by clear * - hn3 hn2 ha20 ha10 hpks hp4; omega
  -- Halve
  obtain ⟨s4, H34, hwf4⟩ := Halve_precond2 hwf3 ha30_0 (by rw [hn3']; decide)
  have hs4 := Halve_sgn H34
  have hn4 := Halve_n H34
  have hl4 := Halve_len H34
  have ha40 := Halve_a0 H34
  have ha4 := Halve_a H34
  have hs4' : toS s4 = true := by rw [← hs4, ← hs3, hs2]; rfl
  have hn4' : toN s4 = 1 := by clear * - hn4 hn3'; omega
  have hl4' : toL s4 = k * 2 + 2 := by clear * - hl4 hl3 hl2; omega
  -- ai 0 s3
  have ha31 := ha3 0
  rw [hn2, hn3', divpow2r_pow2sub1 0 (k * 2 + 1) (Nat.succ_pos _), Nat.add_sub_cancel,
    divpow2r_zero, ← ha21, ha11] at ha31
  have ha31' : ai 0 s3 = 2 ^ (k * 2 + 2) - 2 := by clear * - ha31 hpks hpks2 hp4; omega
  -- Increments (inc) by 2^(k*2+2) - 2
  obtain ⟨s5, I45, hwf5⟩ := Increments_inc_precond2 (2 ^ (k * 2 + 2) - 2) hwf4 hs4'
    (by rw [hl4', hn4', show k * 2 + 2 - 2 = k * 2 from rfl]; clear * - hp4 hpks hpks2; omega)
    (by rw [hl4', hn4']; clear * - hpks hpks2 hp4; omega)
    (by clear * - ha40 ha31' ha30_0 hpks hpks2 hp4; omega)
  have hs5 := Increments_sgn I45
  have hn5 := Increments_n I45
  have hl5 := Increments_len I45
  have ha50 := Increments_a0 I45
  have ha5 := Increments_a I45
  rw [hs4', ite_eq_left rfl] at hn5 ha50 ha5
  have ha50' : s5.1 = 1 := by clear * - ha50 hn5 ha40 ha31' ha30_0 hpks hpks2 hp4; omega
  have hn5' : toN s5 = 2 ^ (k * 2 + 2) - 1 := by clear * - hn5 hn4' hpks hpks2 hp4; omega
  have hl5' : toL s5 = k * 2 + 2 := by clear * - hl5 hl4'; omega
  have hs5' : toS s5 = true := by rw [← hs5]; exact hs4'
  -- Overflow
  obtain ⟨s6, O56, hwf6⟩ := Overflow_precond hwf5 hs5' (by rw [hl5']; exact hn5') ha50'
  have hs6 := Overflow_sgn O56
  have hn6 := Overflow_n O56
  have hl6 := Overflow_len O56
  have ha60 := Overflow_a0 O56
  have ha6 := Overflow_a O56
  rw [hl5', show k * 2 + 2 - 1 = k * 2 + 1 from rfl] at ha6
  rw [hn2, hn3'] at ha3
  rw [hn4', hn5'] at ha5
  obtain ⟨ha61', ha6i, ha6last'⟩ := e''_overflow_digits hk hl1' ha1 ha1' ha2 ha3 ha4 ha5 ha6
  rw [show 2 ^ (k * 2 + 2) - 2 = (2 ^ (k * 2 + 2) - 3) + 1 by clear * - hpks hpks2 hp4; omega] at I45
  exact ⟨s6, ZIHIO.intro s2.1 (2 ^ (k * 2 + 2) - 3) s1 s2 s3 s4 s5 s6
    Z12 I23 H34 I45 O56 hwf6 hs6 hn6 (by clear * - hl6 hl5'; omega) (by clear * - ha60 ha50'; omega)
    ha61' ha6i ha6last'⟩

lemma zihio_inv {k : ℕ} {e ne : S17} (h : ZIHIO k e ne) :
    WF1 ne ∧ toS ne = false ∧ toN ne = 0 ∧ toL ne = k * 2 + 3 ∧ ne.1 = 1 ∧
      ai 0 ne = 2 ^ (k * 2 + 2) - 4 ∧
      (∀ i, 2 ≤ i → i ≤ k * 2 + 2 → ai' i ne = 2 ^ (k * 2 + 3 - i) - i % 2 * 2) ∧
      ai' (k * 2 + 3) ne = 0 := by
  cases h with
  | intro _ _ _ _ _ _ _ _ _ _ _ _ _ hwf6 hs6 hn6 hl6 ha60 ha61 ha6 ha6last =>
      exact ⟨hwf6, hs6, hn6, hl6, ha60, ha61, ha6, ha6last⟩

/-- Coq `ZIHIO_emb`. -/
lemma ZIHIO_emb {k : ℕ} (_hk : k ≠ 0) {e ne : S17} (HZ : ZIHIO k e ne) :
    ∃ ne', Embanked ne ne' (2 ^ (k * 2 + 3) - 1) (2 ^ (k * 2 + 2) - 1)
      (2 ^ (k * 2 + 3) - 4) (2 ^ (k * 2 + 2) - 2) := by
  obtain ⟨hwf, hs, hn, hl, ha0, ha1, ha, _⟩ := zihio_inv HZ
  have hp1 : 0 < 2 ^ (k * 2 + 1) := Nat.two_pow_pos _
  have hps1 : (2:ℕ) ^ (k * 2 + 2) = 2 ^ (k * 2 + 1) + 2 ^ (k * 2 + 1) := two_pow_succ' _
  have hps2 : (2:ℕ) ^ (k * 2 + 3) = 2 ^ (k * 2 + 2) + 2 ^ (k * 2 + 2) := two_pow_succ' _
  have ha2v : ai 1 ne = 2 ^ (k * 2 + 1) := by
    have h2 := ha 2 le_rfl (by clear * -; omega)
    simpa only [ai', show k * 2 + 3 - 2 = k * 2 + 1 from rfl,
      show (2:ℕ) % 2 * 2 = 0 from rfl, Nat.sub_zero] using h2
  obtain ⟨s6, s_1, h_1, s_2, h_2, Hwemb⟩ := weakly_embanked_precond hwf hs hn
    (by rw [hl]; clear * -; omega) (ha0 ▸ ⟨0, rfl⟩)
    (by rw [ha0, hl]; clear * - hp1 hps1 hps2; omega)
    (by rw [ha1, hl, show k * 2 + 3 - 1 = k * 2 + 2 from rfl]; clear * - hp1 hps1; omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, n3e, n4e, n5e, n6e, a60, -⟩ :=
    weaklyEmbanked_fields Hwemb
  rw [hl, ha0] at n3e n4e
  rw [show k * 2 + 3 - 1 = k * 2 + 2 from rfl] at n4e
  rw [hl, ha1, show k * 2 + 3 - 1 = k * 2 + 2 from rfl] at n5e
  rw [hl, ha1, show k * 2 + 3 - 2 = k * 2 + 1 from rfl] at n6e
  rw [hl, show k * 2 + 3 - 2 = k * 2 + 1 from rfl] at a60
  have hs_1 : s_1 = 2 ^ (k * 2 + 3) - 1 := by clear * - n3e; omega
  have hh_1 : h_1 = 2 ^ (k * 2 + 2) - 1 := by clear * - n4e; omega
  have hs_2 : s_2 = 2 ^ (k * 2 + 3) - 4 := by clear * - n5e hp1 hps1 hps2; omega
  have hh_2 : h_2 = 2 ^ (k * 2 + 2) - 2 := by clear * - n6e hp1 hps1; omega
  have e40 : divpow2r (2 ^ (k * 2 + 2) - 1) 0 = 2 ^ (k * 2 + 1) :=
    divpow2r_pow2sub1 0 (k * 2 + 2) (Nat.succ_pos _)
  have e31 : divpow2r (2 ^ (k * 2 + 3) - 1) 1 = 2 ^ (k * 2 + 1) :=
    divpow2r_pow2sub1 1 (k * 2 + 3) (by clear * -; omega)
  have e50 : divpow2r (2 ^ (k * 2 + 3) - 4) 0 = 2 ^ (k * 2 + 2) - 2 := by
    rw [divpow2r_zero]; clear * - hp1 hps1 hps2; omega
  rw [hs_1, hh_1, hs_2, ha2v, e40, e31, e50] at a60
  obtain ⟨s7, Hemb⟩ := embanked_precond Hwemb (by clear * - a60 hh_2 hp1 hps1; omega)
  rw [hs_1, hh_1, hs_2, hh_2] at Hemb
  exact ⟨s7, Hemb⟩

/-- Coq `ZIHIO_emb_Add2`. -/
lemma ZIHIO_emb_Add2 {k : ℕ} (hk : k ≠ 0) {e ne ne' : S17} (HZ : ZIHIO k e ne)
    (He : Embanked ne ne' (2 ^ (k * 2 + 3) - 1) (2 ^ (k * 2 + 2) - 1)
      (2 ^ (k * 2 + 3) - 4) (2 ^ (k * 2 + 2) - 2)) :
    Add2 (k * 2 + 1) ne ne' := by
  obtain ⟨_, _, _, hl, ha0, ha1, ha, halast⟩ := zihio_inv HZ
  have hp4 := pow22k_lower_bound hk
  have hps0 : (2:ℕ) ^ (k * 2 + 1) = 2 ^ (k * 2) + 2 ^ (k * 2) := two_pow_succ' _
  have hps1 : (2:ℕ) ^ (k * 2 + 2) = 2 ^ (k * 2 + 1) + 2 ^ (k * 2 + 1) := two_pow_succ' _
  have hps2 : (2:ℕ) ^ (k * 2 + 3) = 2 ^ (k * 2 + 2) + 2 ^ (k * 2 + 2) := two_pow_succ' _
  have He' : Embanked ne ne' (2 ^ toL ne - 1) (2 ^ (k * 2 + 2) - 1)
      (2 ^ (k * 2 + 3) - 4) (2 ^ (k * 2 + 2) - 2) := hl.symm ▸ He
  have hhalf1 : (2 ^ (k * 2 + 3) - 4) / 2 = 2 ^ (k * 2 + 2) - 2 := by clear * - hps1 hps2 hp4; omega
  have hhalf2 : (2 ^ (k * 2 + 2) - 2) / 2 = 2 ^ (k * 2 + 1) - 1 := by clear * - hps0 hps1 hp4; omega
  refine Add2.intro _ _ _ fun t => ?_
  cases t with
  | zero =>
    obtain ⟨a70, -, -, -, hs7n, -⟩ := embanked_fields He
    rw [hl, hs7n, Nat.sub_zero, show k * 2 + 3 - 2 = k * 2 + 1 from rfl,
      divpow2r_zero, divpow2r_pow2sub1 0 (k * 2 + 2) (Nat.succ_pos _),
      divpow2r_pow2sub1 1 (k * 2 + 3) (by clear * -; omega),
      show k * 2 + 2 - (0 + 1) = k * 2 + 1 from rfl,
      show k * 2 + 3 - (1 + 1) = k * 2 + 1 from rfl] at a70
    have h2v : ai 1 ne = 2 ^ (k * 2 + 1) := by
      have h2 := ha 2 le_rfl (by clear * -; omega)
      simpa only [ai', show k * 2 + 3 - 2 = k * 2 + 1 from rfl,
        show (2:ℕ) % 2 * 2 = 0 from rfl, Nat.sub_zero] using h2
    rw [h2v] at a70
    simp only [ai']
    rw [ite_eq_right (Nat.zero_ne_add_one _)]
    clear * - a70 ha0 hps0 hps1 hps2 hp4; omega
  | succ j =>
    have haj := embanked_a7_cancel_s1 He' j
    rw [hl, show k * 2 + 3 - 1 = k * 2 + 2 from rfl] at haj
    simp only [ai']
    cases j with
    | zero =>
      rw [ite_eq_right (by clear * - hk; omega)] at haj ⊢
      rw [← divpow2r_div2, hhalf1, divpow2r_zero,
        divpow2r_pow2sub1 1 (k * 2 + 2) (by clear * -; omega)] at haj
      have h3v : ai 2 ne = 2 ^ (k * 2) - 2 := by
        have h3 := ha 3 (by clear * -; omega) (by clear * - hk; omega)
        simpa only [ai', show k * 2 + 3 - 3 = k * 2 from rfl] using h3
      rw [h3v, show k * 2 + 2 - 2 = k * 2 from rfl] at haj
      rw [ha1]
      clear * - haj hps0 hps1 hp4; omega
    | succ u =>
      rw [← divpow2r_div2, hhalf1, ← divpow2r_div2, hhalf2,
        divpow2r_pow2sub1_succ, Nat.add_assoc, zihio_divpow2r_val (k * 2 + 1) u,
        show u + 1 + 2 = u + 3 from rfl] at haj
      have hcancel : ai (u + 1) ne' = ai (u + 3) ne + (if u + 3 = k * 2 + 2 then 1 else 0) +
          if u + 1 < k * 2 + 1 then 3 * 2 ^ (k * 2 + 1 - u - 2)
          else if u + 1 = k * 2 + 1 then 2 else 0 := by
        clear * - haj; omega
      rw [hcancel]
      rcases (by clear * -; omega :
          u + 1 < k * 2 ∨ u + 1 = k * 2 ∨ u + 1 = k * 2 + 1 ∨ k * 2 + 2 ≤ u + 1) with hc | hc | hc | hc
      · rw [ite_eq_right (by clear * - hc; omega),
          ite_eq_right (by clear * - hc; omega),
          ite_eq_left (Nat.lt_succ_of_lt hc)]
        have h1 := ha (u + 4) (by clear * -; omega) (by clear * - hc; omega)
        have h2 := ha (u + 2) (by clear * -; omega) (by clear * - hc; omega)
        simp only [ai'] at h1 h2
        rw [h1, h2, show k * 2 + 3 - (u + 4) = k * 2 - 1 - u by clear * -; omega,
          show k * 2 + 1 - u - 2 = k * 2 - 1 - u by clear * -; omega,
          show (u + 4) % 2 = (u + 2) % 2 by clear * -; omega]
        have hq : 2 ^ (k * 2 + 3 - (u + 2)) = 4 * 2 ^ (k * 2 - 1 - u) := by
          rw [show k * 2 + 3 - (u + 2) = (k * 2 - 1 - u) + 2 by clear * - hc; omega, pow_add,
            show (2:ℕ) ^ 2 = 4 from rfl]; exact Nat.mul_comm _ 4
        have h2p : 2 ≤ 2 ^ (k * 2 - 1 - u) :=
          Nat.pow_le_pow_right (i := 1) Nat.zero_lt_two (by clear * - hc; omega)
        clear * - hq h2p; omega
      · rw [ite_eq_left (by clear * - hc; omega),
          ite_eq_left (by clear * - hc; omega),
          ite_eq_left (hc ▸ Nat.lt_succ_self _)]
        have h1 : ai (u + 3) ne = 0 := by
          simp only [ai'] at halast; rwa [show u + 3 = k * 2 + 2 by clear * - hc; omega]
        have h2 := ha (u + 2) (by clear * -; omega) (by clear * - hc; omega)
        simp only [ai'] at h2
        rw [h1, h2, show k * 2 + 1 - u - 2 = 0 by clear * - hc; omega,
          show k * 2 + 3 - (u + 2) = 2 by clear * - hc; omega,
          show (u + 2) % 2 = 1 by rw [show u + 2 = k * 2 + 1 by clear * - hc; omega]; exact mul2_add1_mod2 k]; rfl
      · rw [ite_eq_right (by clear * - hc; omega),
          ite_eq_right (by clear * - hc; omega),
          ite_eq_right (hc ▸ Nat.lt_irrefl _), ite_eq_left hc]
        have h1 : ai (u + 3) ne = 0 := ai_out_of_bound (by rw [hl]; clear * - hc; omega)
        have h2 := ha (u + 2) (by clear * -; omega) (by clear * - hc; omega)
        simp only [ai'] at h2
        rw [h1, h2, show k * 2 + 3 - (u + 2) = 1 by clear * - hc; omega,
          show (u + 2) % 2 = 0 by rw [show u + 2 = (k + 1) * 2 by clear * - hc; omega]; exact mul2_mod2 _]; rfl
      · rw [ite_eq_right (by clear * - hc; omega),
          ite_eq_right (by clear * - hc; omega),
          ite_eq_right (by clear * - hc; omega), ite_eq_right (by clear * - hc; omega),
          ai_out_of_bound (i := u + 3) (by rw [hl]; clear * - hc; omega)]
        rcases Nat.eq_or_lt_of_le hc with heq | hgt
        · simp only [ai'] at halast; rw [← heq, halast]
        · rw [ai_out_of_bound (i := u + 1) (by rw [hl]; exact hgt)]

/-- Coq `ZIHIO_embanked_batch`: the ZIHIO-produced embanked step extends to a
full batch at index `k*2+1`, and the resulting configuration has the clean
doubled digit profile. -/
lemma ZIHIO_embanked_batch {k : ℕ} (hk : k ≠ 0) {e ne ne' : S17}
    (HZ : ZIHIO k e ne)
    (He : Embanked ne ne' (2 ^ (k * 2 + 3) - 1) (2 ^ (k * 2 + 2) - 1)
      (2 ^ (k * 2 + 3) - 4) (2 ^ (k * 2 + 2) - 2)) :
    ∃ n'ne, EmbankedBatch (k * 2 + 1) ne n'ne
        (2 ^ (k * 2 + 2) - 1) (2 ^ (k * 2 + 2) - 2) ∧
      toL n'ne = k * 2 + 3 ∧
      ai' 0 n'ne = 1 ∧
      ai' 1 n'ne = 2 ^ (k * 2 + 2) - 2 ∧
      (∀ i, 2 ≤ i →
        ai' i n'ne = if i < k * 2 + 3 then 2 ^ (k * 2 + 3 - i) else 0) := by
  have Ha := ZIHIO_emb_Add2 hk HZ He
  obtain ⟨n'ne, Heb⟩ := embanked_embanked_batch He Ha
  obtain ⟨_, _, _, hl, ha0, ha1, ha, halast⟩ := zihio_inv HZ
  have hln : toL n'ne = k * 2 + 3 := by rw [← embanked_batch_len Heb, hl]
  have hpar := mul2_add1_mod2 k
  have hp2 : (4:ℕ) ≤ 2 ^ (k * 2 + 2) := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left 2 _)
  obtain ⟨hb0, hb1⟩ := embanked_batch_a0_a1 Heb
  rw [hpar] at hb0 hb1
  have HA := embanked_batch_Add2s Heb
  refine ⟨n'ne, Heb, hln, by simp only [ai'] at hb0 ⊢; rw [hb0, ha0],
    by simp only [ai'] at hb1 ⊢; rw [hb1, ha1]; clear * - hp2; omega, fun i hi => ?_⟩
  have hadd := add2s_inv HA i
  rw [hpar] at hadd
  rcases (by clear * -; omega : i ≤ k * 2 + 2 ∨ i = k * 2 + 3 ∨ k * 2 + 4 ≤ i) with hc | hc | hc
  · rw [ite_eq_left (Nat.lt_succ_of_le hc)]
    rw [ha i hi hc] at hadd
    have hpw : (2:ℕ) ≤ 2 ^ (k * 2 + 3 - i) :=
      Nat.pow_le_pow_right (i := 1) Nat.zero_lt_two (by clear * - hc; omega)
    clear * - hadd hpw hc; split_ifs at hadd <;> omega
  · subst hc
    rw [ite_eq_right (Nat.lt_irrefl _)]
    rw [halast, ite_eq_right (by clear * -; omega)] at hadd
    exact hadd.symm
  · rw [ite_eq_right (by clear * - hc; omega)]
    have hv : ai' i ne = 0 := by
      cases i with
      | zero => cases hi
      | succ m => exact ai_out_of_bound (by rw [hl]; clear * - hc; omega)
    rw [hv, ite_eq_right (by clear * - hc; omega)] at hadd
    exact hadd.symm

/-- Coq `last_step`: from the post-ZIHIO batch profile, one more batch lands
exactly on `Base (k+1)`. -/
lemma last_step {k : ℕ} {e ne : S17}
    (Heb : EmbankedBatch (k * 2 + 1) e ne
      (2 ^ (k * 2 + 2) - 1) (2 ^ (k * 2 + 2) - 2))
    (hl : toL ne = k * 2 + 3)
    (ha0 : ai' 0 ne = 1)
    (ha1 : ai' 1 ne = 2 ^ (k * 2 + 2) - 2)
    (ha : ∀ i, 2 ≤ i →
      ai' i ne = if i < k * 2 + 3 then 2 ^ (k * 2 + 3 - i) else 0) :
    ∃ b h_1 h_2, EmbankedBatch 1 ne b h_1 h_2 ∧ BaseS (k + 1) b := by
  have hp2 : (4:ℕ) ≤ 2 ^ (k * 2 + 2) := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_add_left 2 _)
  have hp3 : (2:ℕ) ^ (k * 2 + 3) = 2 ^ (k * 2 + 2) + 2 ^ (k * 2 + 2) := two_pow_succ' _
  obtain ⟨b, hb⟩ := embanked_batch_precond' Heb
    (by rw [hl, ha0]; clear * - hp2 hp3; omega)
    (by rw [hl, show k * 2 + 3 - 1 = k * 2 + 2 from rfl, ha1]; clear * - hp2; omega)
  rw [mul2_add1_mod2] at hb
  have hctz : ctzS (2 ^ (k * 2 + 2) - 2) = 0 := by
    rw [show 2 ^ (k * 2 + 2) - 2 = 2 ^ (k * 2 + 2) - 0 - 2 from rfl,
      ctzS_sub (i := k * 2 + 2) (m := 0) (Nat.succ_pos _) (by clear * - hp2; omega)]
    exact ctzS_even_0 rfl
  have hb1 : EmbankedBatch 1 ne b (2 ^ (k * 2 + 2) - 1) (2 ^ (k * 2 + 2) - 1) := by
    have h : EmbankedBatch (ctzS (2 ^ (k * 2 + 2) - 2) + 1) ne b
        (2 ^ (k * 2 + 2) - 1) (2 ^ (k * 2 + 2) - 2 + 1) := hb
    rwa [hctz, show 2 ^ (k * 2 + 2) - 2 + 1 = 2 ^ (k * 2 + 2) - 1 by clear * - hp2; omega] at h
  have HA := embanked_batch_Add2s hb1
  refine ⟨b, _, _, hb1, BaseS.intro _ ?_ ?_ (by rw [← embanked_batch_len hb1, hl]; clear * -; omega)⟩
  · have h0 := add2s_inv HA 0
    rw [ite_eq_right (by decide)] at h0
    simpa only [ai', Nat.add_zero] using h0.symm.trans ha0
  · intro i
    have hi := add2s_inv HA (i + 1)
    cases i with
    | zero =>
      rw [ite_eq_left ⟨le_rfl, rfl⟩, ha1] at hi
      simp only [ai'] at hi
      rw [show (k + 1) * 2 = k * 2 + 2 by clear * -; omega, ite_eq_left (Nat.succ_pos _), Nat.sub_zero]
      clear * - hi hp2; omega
    | succ m =>
      rw [ite_eq_right (by clear * -; omega), ha (m + 2) (Nat.le_add_left 2 m)] at hi
      simp only [ai'] at hi
      rw [← hi, Nat.add_zero, show (k + 1) * 2 = k * 2 + 2 by clear * -; omega]
      by_cases hc : m + 2 < k * 2 + 3
      · rw [ite_eq_left hc, ite_eq_left (Nat.lt_of_succ_lt_succ hc),
          show k * 2 + 2 - (m + 1) = k * 2 + 3 - (m + 2) by clear * -; omega]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (Nat.succ_lt_succ h))]

end Deciders.Skelet.Skelet17
