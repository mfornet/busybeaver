import Busybeaver.Deciders.NGramCPS.SearchMonotonicity

open TM

namespace NGramCPS

/-- `insertIfNew` can only keep the array size unchanged or increase it by one. -/
lemma size_le_insertIfNew [DecidableEq α] (as : Array α) (a : α) :
    as.size ≤ (insertIfNew as a).size := by
  unfold insertIfNew
  by_cases h : a ∈ as <;> simp [h]

/-- `insertAllIfNew` only grows the base array; it never removes entries. -/
lemma size_le_insertAllIfNew [DecidableEq α] (base extra : Array α) :
    base.size ≤ (insertAllIfNew base extra).size := by
  unfold insertAllIfNew
  induction extra.toList generalizing base with
  | nil => exact Nat.le_refl _
  | cons a xs IH => exact Nat.le_trans (size_le_insertIfNew base a) (IH (insertIfNew base a))

/-- If `insertIfNew` does not change the size, it was in the no-op branch. -/
lemma insertIfNew_eq_of_size_eq [DecidableEq α] {as : Array α} {a : α}
    (hsize : (insertIfNew as a).size = as.size) :
    insertIfNew as a = as := by
  unfold insertIfNew at hsize ⊢
  by_cases h : a ∈ as
  · simp [h]
  · simp [h] at hsize

/-- If `insertAllIfNew` preserves the size, every fold step was a no-op. -/
lemma insertAllIfNew_eq_of_size_eq [DecidableEq α] {base extra : Array α}
    (hsize : (insertAllIfNew base extra).size = base.size) :
    insertAllIfNew base extra = base := by
  unfold insertAllIfNew at hsize ⊢
  suffices ∀ (xs : List α) (b : Array α),
      (xs.foldl insertIfNew b).size = b.size → xs.foldl insertIfNew b = b from
    this extra.toList base hsize
  intro xs
  induction xs with
  | nil => intro b _; rfl
  | cons a xs IH =>
      intro b hs
      have hle1 : b.size ≤ (insertIfNew b a).size := size_le_insertIfNew b a
      have hle2 : (insertIfNew b a).size ≤ (xs.foldl insertIfNew (insertIfNew b a)).size := by
        simpa [insertAllIfNew] using size_le_insertAllIfNew (insertIfNew b a) xs.toArray
      have h1 : (insertIfNew b a).size = b.size := Nat.le_antisymm (hs ▸ hle2) hle1
      have hfirst : insertIfNew b a = b := insertIfNew_eq_of_size_eq h1
      simpa only [List.foldl_cons, hfirst] using IH b (by simpa only [List.foldl_cons, hfirst] using hs)

/-- Every element listed in `extra` ends up present in `insertAllIfNew base extra`. -/
lemma mem_insertAllIfNew_of_mem_extra [DecidableEq α] {base extra : Array α} {x : α}
    (hx : x ∈ extra) :
    x ∈ insertAllIfNew base extra := by
  unfold insertAllIfNew
  suffices ∀ (xs : List α) (b : Array α), x ∈ xs → x ∈ xs.foldl insertIfNew b from
    this extra.toList base (Array.mem_toList_iff.mpr hx)
  intro xs
  induction xs with
  | nil => intro _ hx; cases hx
  | cons a xs IH =>
      intro b hx
      rcases List.mem_cons.mp hx with rfl | hxrest
      · have hmem : x ∈ insertIfNew b x := by
          unfold insertIfNew; by_cases hx : x ∈ b <;> simp [hx]
        simpa [insertAllIfNew] using
          mem_insertAllIfNew_of_mem (base := insertIfNew b x) (extra := xs.toArray) hmem
      · exact IH (insertIfNew b a) hxrest

/-- Every current-step successor is present in the updated known-partial-config array. -/
lemma mem_addSuccessors_known_of_mem_successor
    {known : Array (PartialConfig l s)} {frontier : List (PartialConfig l s)}
    {successors : Array (PartialConfig l s)} {x : PartialConfig l s}
    (hx : x ∈ successors) :
    x ∈ (addSuccessors known frontier successors).1 := by
  unfold addSuccessors
  suffices ∀ (xs : List (PartialConfig l s)) (k : Array (PartialConfig l s))
      (f : List (PartialConfig l s)), x ∈ xs →
      x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2)) (k, f)).1 from
    this successors.toList known frontier (Array.mem_toList_iff.mpr hx)
  intro xs
  induction xs with
  | nil => intro _ _ hx; cases hx
  | cons cfg xs IH =>
      intro k f hx
      by_cases hcfg : cfg ∈ k
      · simp only [List.foldl_cons, hcfg, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | hxrest
        · simpa [addSuccessors] using
            mem_addSuccessors_known_of_mem (known := k) (frontier := f) (successors := xs.toArray) hcfg
        · exact IH k f hxrest
      · simp only [List.foldl_cons, hcfg, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | hxrest
        · simpa [addSuccessors] using
            mem_addSuccessors_known_of_mem (known := k.push x) (frontier := x :: f)
              (successors := xs.toArray) (Array.mem_push_self)
        · exact IH (k.push cfg) (cfg :: f) hxrest

/-- Anything newly known but not previously known is also present in the updated frontier. -/
lemma mem_addSuccessors_frontier_of_not_mem_known_of_mem_knownResult
    {known : Array (PartialConfig l s)} {frontier : List (PartialConfig l s)}
    {successors : Array (PartialConfig l s)} {x : PartialConfig l s}
    (hxnot : x ∉ known)
    (hx : x ∈ (addSuccessors known frontier successors).1) :
    x ∈ (addSuccessors known frontier successors).2 := by
  unfold addSuccessors at hx ⊢
  suffices ∀ (xs : List (PartialConfig l s)) (k : Array (PartialConfig l s))
      (f : List (PartialConfig l s)), x ∉ k →
      x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2)) (k, f)).1 →
      x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2)) (k, f)).2 from
    this successors.toList known frontier hxnot hx
  intro xs
  induction xs with
  | nil => intro _ _ hnot hmem; exact (hnot hmem).elim
  | cons cfg xs IH =>
      intro k f hnot hmem
      by_cases hcfg : cfg ∈ k
      · simp only [List.foldl_cons, hcfg, ↓reduceIte] at hmem ⊢
        exact IH k f hnot hmem
      · simp only [List.foldl_cons, hcfg, ↓reduceIte] at hmem ⊢
        by_cases hxcfg : x = cfg
        · subst hxcfg
          simpa [addSuccessors] using
            mem_addSuccessors_frontier_of_mem (known := k.push x) (frontier := x :: f)
              (successors := xs.toArray) List.mem_cons_self
        · exact IH (k.push cfg) (cfg :: f)
            (fun hm => (Array.mem_push.mp hm).elim hnot hxcfg) hmem

private lemma runRound_closed_invariants :
    ∀ {remaining : ℕ} {state finalState : SearchState l s} {changed : Bool},
      runRound M remaining state changed = .closed finalState →
      changed = false ∧
      state.leftNGrams = finalState.leftNGrams ∧
      state.rightNGrams = finalState.rightNGrams
  | 0, state, _, changed, hRound => by
      cases hfrontier : state.frontier with
      | nil => cases changed <;> simp [runRound, hfrontier] at hRound; cases hRound; exact ⟨rfl, rfl, rfl⟩
      | cons _ _ => simp [runRound, hfrontier] at hRound
  | remaining + 1, state, _, changed, hRound => by
      cases hfrontier : state.frontier with
      | nil => cases changed <;> simp [runRound, hfrontier] at hRound; cases hRound; exact ⟨rfl, rfl, rfl⟩
      | cons hd tl =>
          unfold runRound at hRound; rw [hfrontier] at hRound; dsimp only at hRound
          cases hstep : stepPartialConfig M state.leftNGrams state.rightNGrams hd with
          | haltingEdge => rw [hstep] at hRound; cases hRound
          | advanced expansion =>
              rw [hstep] at hRound; dsimp only at hRound
              obtain ⟨hch', hl', hr'⟩ := runRound_closed_invariants hRound
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hch'
              obtain ⟨⟨hch, hls⟩, hrs⟩ := hch'
              exact ⟨hch, (insertAllIfNew_eq_of_size_eq hls).symm.trans hl',
                (insertAllIfNew_eq_of_size_eq hrs).symm.trans hr'⟩

/-- A `runRound` result can only be `.closed` if its `changed` flag is false. -/
lemma runRound_closed_changed_false
    {remaining : ℕ} {state finalState : SearchState l s} {changed : Bool}
    (hRound : runRound M remaining state changed = .closed finalState) :
    changed = false :=
  (runRound_closed_invariants hRound).1

/-- Closed rounds do not change the left `n`-gram set. -/
lemma runRound_closed_leftNGrams_eq
    {remaining : ℕ} {state finalState : SearchState l s} {changed : Bool}
    (hRound : runRound M remaining state changed = .closed finalState) :
    state.leftNGrams = finalState.leftNGrams :=
  (runRound_closed_invariants hRound).2.1

/-- Closed rounds do not change the right `n`-gram set. -/
lemma runRound_closed_rightNGrams_eq
    {remaining : ℕ} {state finalState : SearchState l s} {changed : Bool}
    (hRound : runRound M remaining state changed = .closed finalState) :
    state.rightNGrams = finalState.rightNGrams :=
  (runRound_closed_invariants hRound).2.2

/-- Any restart state returned by `runRound` has its frontier reset to all known configs. -/
lemma runRound_restart_has_fullFrontier :
    ∀ {bound remaining : ℕ} {state restartState : SearchState l s} {changed : Bool},
      runRound M bound state changed = .restart remaining restartState →
      restartState.frontier = restartState.partialConfigs.toList
  | 0, _, state, _, changed, hRound => by
      cases hfrontier : state.frontier with
      | nil => cases changed <;> simp [runRound, hfrontier] at hRound; rcases hRound with ⟨rfl, rfl⟩; rfl
      | cons _ _ => simp [runRound, hfrontier] at hRound
  | bound + 1, _, state, _, changed, hRound => by
      cases hfrontier : state.frontier with
      | nil => cases changed <;> simp [runRound, hfrontier] at hRound; rcases hRound with ⟨rfl, rfl⟩; rfl
      | cons hd tl =>
          unfold runRound at hRound; rw [hfrontier] at hRound; dsimp only at hRound
          cases hstep : stepPartialConfig M state.leftNGrams state.rightNGrams hd with
          | haltingEdge => rw [hstep] at hRound; cases hRound
          | advanced expansion =>
              rw [hstep] at hRound; dsimp only at hRound
              exact runRound_restart_has_fullFrontier hRound

/-- Any closed `runSearchOuter` result comes from a final `runRound` with full frontier. -/
lemma runSearchOuter_closed_extract_finalRound :
    ∀ {rounds remaining : ℕ} {state finalState : SearchState l s},
      state.frontier = state.partialConfigs.toList →
      runSearchOuter M rounds remaining state = .closed finalState →
      ∃ remaining' state',
        runRound M remaining' state' false = .closed finalState ∧
        state'.frontier = state'.partialConfigs.toList
  | 0, _, _, _, _, hSearch => by cases hSearch
  | rounds + 1, remaining, state, finalState, hfrontier, hSearch => by
      unfold runSearchOuter at hSearch
      cases hRound : runRound M remaining state false with
      | closed roundState =>
          rw [hRound] at hSearch; cases hSearch; exact ⟨remaining, state, hRound, hfrontier⟩
      | haltingEdge | timeout =>
          rw [hRound] at hSearch; cases hSearch
      | restart remaining' restartState =>
          rw [hRound] at hSearch
          exact runSearchOuter_closed_extract_finalRound
            (runRound_restart_has_fullFrontier (M := M) hRound) hSearch

/-- Any closed `runSearch` result comes from a final `runRound` with full frontier. -/
lemma runSearch_closed_extract_finalRound (cfg : NGramCPSConfig) {finalState : SearchState l s}
    (hSearch : runSearch M cfg.bound (initialState cfg) = .closed finalState) :
    ∃ remaining state,
      runRound M remaining state false = .closed finalState ∧
      state.frontier = state.partialConfigs.toList :=
  runSearchOuter_closed_extract_finalRound (M := M) (by simp [initialState]) hSearch

/-- A closed `runRound` processes every partial configuration in the frontier or newly added. -/
lemma runRound_closed_fixpoint_of_frontier_or_new :
    ∀ {remaining : ℕ} {state finalState : SearchState l s} {changed : Bool}
      (_ : runRound M remaining state changed = .closed finalState)
      {pc : PartialConfig l s}
      (_ : pc ∈ state.frontier ∨ (pc ∈ finalState.partialConfigs ∧ pc ∉ state.partialConfigs)),
      ∃ expansion,
        stepPartialConfig M finalState.leftNGrams finalState.rightNGrams pc = .advanced expansion ∧
        (∀ ng ∈ expansion.leftNGrams, ng ∈ finalState.leftNGrams) ∧
        (∀ ng ∈ expansion.rightNGrams, ng ∈ finalState.rightNGrams) ∧
        (∀ pc' ∈ expansion.successors, pc' ∈ finalState.partialConfigs)
  | 0, state, finalState, changed, hRound, pc, hpc => by
      cases hfrontier : state.frontier with
      | nil =>
          cases changed <;> simp [runRound, hfrontier] at hRound
          cases hRound
          rcases hpc with hfront | hnew
          · rw [hfrontier] at hfront; cases hfront
          · exact (hnew.2 hnew.1).elim
      | cons _ _ => simp [runRound, hfrontier] at hRound
  | remaining + 1, state, finalState, changed, hRound, pc, hpc => by
      cases hfrontier : state.frontier with
      | nil =>
          cases changed <;> simp [runRound, hfrontier] at hRound
          cases hRound
          rcases hpc with hfront | hnew
          · rw [hfrontier] at hfront; cases hfront
          · exact (hnew.2 hnew.1).elim
      | cons hd tl =>
          obtain ⟨_, hleftEq, hrightEq⟩ := runRound_closed_invariants hRound
          unfold runRound at hRound; rw [hfrontier] at hRound; dsimp only at hRound
          cases hstep : stepPartialConfig M state.leftNGrams state.rightNGrams hd with
          | haltingEdge => rw [hstep] at hRound; cases hRound
          | advanced expansion =>
              rw [hstep] at hRound; dsimp only at hRound
              rcases hpc with hfront | hnew
              · rw [hfrontier] at hfront
                rcases List.mem_cons.mp hfront with rfl | hpc_tl
                · exact ⟨expansion, hleftEq ▸ hrightEq ▸ hstep,
                    fun _ h => runRound_closed_preserves_leftNGram_mem hRound (mem_insertAllIfNew_of_mem_extra h),
                    fun _ h => runRound_closed_preserves_rightNGram_mem hRound (mem_insertAllIfNew_of_mem_extra h),
                    fun _ h => runRound_closed_preserves_partialConfig_mem hRound (mem_addSuccessors_known_of_mem_successor h)⟩
                · exact runRound_closed_fixpoint_of_frontier_or_new hRound
                    (Or.inl (mem_addSuccessors_frontier_of_mem hpc_tl))
              · by_cases hpcNext : pc ∈ (addSuccessors state.partialConfigs tl expansion.successors).1
                · exact runRound_closed_fixpoint_of_frontier_or_new hRound
                    (Or.inl (mem_addSuccessors_frontier_of_not_mem_known_of_mem_knownResult hnew.2 hpcNext))
                · exact runRound_closed_fixpoint_of_frontier_or_new hRound (Or.inr ⟨hnew.1, hpcNext⟩)

/-- A closed `runRound` started from a full frontier yields a one-step fixpoint for every config. -/
lemma runRound_closed_fixpoint_of_fullFrontier
    {remaining : ℕ} {state finalState : SearchState l s}
    (hRound : runRound M remaining state false = .closed finalState)
    (hfrontier : state.frontier = state.partialConfigs.toList)
    {pc : PartialConfig l s} (hpc : pc ∈ finalState.partialConfigs) :
    ∃ expansion,
      stepPartialConfig M finalState.leftNGrams finalState.rightNGrams pc = .advanced expansion ∧
      (∀ ng ∈ expansion.leftNGrams, ng ∈ finalState.leftNGrams) ∧
      (∀ ng ∈ expansion.rightNGrams, ng ∈ finalState.rightNGrams) ∧
      (∀ pc' ∈ expansion.successors, pc' ∈ finalState.partialConfigs) :=
  runRound_closed_fixpoint_of_frontier_or_new (M := M) hRound <|
    if hknown : pc ∈ state.partialConfigs then
      Or.inl (hfrontier ▸ Array.mem_toList_iff.mpr hknown)
    else
      Or.inr ⟨hpc, hknown⟩

end NGramCPS
