import Busybeaver.Deciders.NGramCPS.FixpointLemmas

/-!
Generic (alphabet-parametric) port of the `NGramCPS` search-algorithm lemmas.
-/

open TM

namespace NGramCPS.Generic

variable {l : ℕ} {α : Type _} [DecidableEq α]

/-! ### `addSuccessors` fold helpers -/

lemma foldl_addStep_known_of_mem (xs : List (PartialConfig l α))
    (known : Array (PartialConfig l α)) (frontier : List (PartialConfig l α)) (b : Bool)
    {x : PartialConfig l α} (hx : x ∈ known) :
    x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2.1, true))
        (known, frontier, b)).1 := by
  induction xs generalizing known frontier b with
  | nil => exact hx
  | cons cfg rest IH =>
      by_cases hcfg : cfg ∈ known
      · simpa [hcfg] using IH known frontier b hx
      · simpa [hcfg] using IH (known.push cfg) (cfg :: frontier) true (Array.mem_push_of_mem cfg hx)

lemma foldl_addStep_frontier_of_mem (xs : List (PartialConfig l α))
    (known : Array (PartialConfig l α)) (frontier : List (PartialConfig l α)) (b : Bool)
    {x : PartialConfig l α} (hx : x ∈ frontier) :
    x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2.1, true))
        (known, frontier, b)).2.1 := by
  induction xs generalizing known frontier b with
  | nil => exact hx
  | cons cfg rest IH =>
      by_cases hcfg : cfg ∈ known
      · simpa [hcfg] using IH known frontier b hx
      · simpa [hcfg] using IH (known.push cfg) (cfg :: frontier) true (List.mem_cons_of_mem cfg hx)

lemma foldl_addStep_known_of_mem_list (xs : List (PartialConfig l α))
    (known : Array (PartialConfig l α)) (frontier : List (PartialConfig l α)) (b : Bool)
    {x : PartialConfig l α} (hx : x ∈ xs) :
    x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2.1, true))
        (known, frontier, b)).1 := by
  induction xs generalizing known frontier b with
  | nil => cases hx
  | cons cfg rest IH =>
      by_cases hcfg : cfg ∈ known
      · rcases List.mem_cons.mp hx with rfl | hx
        · simpa [hcfg] using foldl_addStep_known_of_mem rest known frontier b hcfg
        · simpa [hcfg] using IH known frontier b hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · simpa [hcfg] using
            foldl_addStep_known_of_mem rest (known.push x) (x :: frontier) true Array.mem_push_self
        · simpa [hcfg] using IH (known.push cfg) (cfg :: frontier) true hx

lemma foldl_addStep_frontier_of_not_mem_known (xs : List (PartialConfig l α))
    (known : Array (PartialConfig l α)) (frontier : List (PartialConfig l α)) (b : Bool)
    {x : PartialConfig l α} (hxnot : x ∉ known)
    (hx : x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2.1, true))
        (known, frontier, b)).1) :
    x ∈ (xs.foldl (fun acc cfg =>
        if cfg ∈ acc.1 then acc else (acc.1.push cfg, cfg :: acc.2.1, true))
        (known, frontier, b)).2.1 := by
  induction xs generalizing known frontier b with
  | nil => exact (hxnot hx).elim
  | cons cfg rest IH =>
      by_cases hcfg : cfg ∈ known
      · simp only [List.foldl_cons, hcfg, ↓reduceIte] at hx ⊢
        exact IH known frontier b hxnot hx
      · simp only [List.foldl_cons, hcfg, ↓reduceIte] at hx ⊢
        by_cases hxcfg : x = cfg
        · subst hxcfg
          exact foldl_addStep_frontier_of_mem rest (known.push x) (x :: frontier) true List.mem_cons_self
        · exact IH (known.push cfg) (cfg :: frontier) true
            (fun hm => (Array.mem_push.mp hm).elim hxnot hxcfg) hx

/-- `addSuccessors` never removes a partial configuration that was already known. -/
lemma mem_addSuccessors_known_of_mem {known : Array (PartialConfig l α)}
    {frontier : List (PartialConfig l α)} {successors : Array (PartialConfig l α)}
    {x : PartialConfig l α} (hx : x ∈ known) :
    x ∈ (addSuccessors known frontier successors).1 :=
  foldl_addStep_known_of_mem successors.toList known frontier false hx

/-- `addSuccessors` never removes an element already present in the frontier list. -/
lemma mem_addSuccessors_frontier_of_mem {known : Array (PartialConfig l α)}
    {frontier : List (PartialConfig l α)} {successors : Array (PartialConfig l α)}
    {x : PartialConfig l α} (hx : x ∈ frontier) :
    x ∈ (addSuccessors known frontier successors).2.1 :=
  foldl_addStep_frontier_of_mem successors.toList known frontier false hx

/-- Every current-step successor is present in the updated known-partial-config array. -/
lemma mem_addSuccessors_known_of_mem_successor
    {known : Array (PartialConfig l α)} {frontier : List (PartialConfig l α)}
    {successors : Array (PartialConfig l α)} {x : PartialConfig l α}
    (hx : x ∈ successors) :
    x ∈ (addSuccessors known frontier successors).1 :=
  foldl_addStep_known_of_mem_list successors.toList known frontier false (Array.mem_toList_iff.mpr hx)

/-- Anything newly known but not previously known is also present in the updated frontier. -/
lemma mem_addSuccessors_frontier_of_not_mem_known_of_mem_knownResult
    {known : Array (PartialConfig l α)} {frontier : List (PartialConfig l α)}
    {successors : Array (PartialConfig l α)} {x : PartialConfig l α}
    (hxnot : x ∉ known)
    (hx : x ∈ (addSuccessors known frontier successors).1) :
    x ∈ (addSuccessors known frontier successors).2.1 :=
  foldl_addStep_frontier_of_not_mem_known successors.toList known frontier false hxnot hx

/-! ### `runRound` monotonicity and invariants -/

variable [Inhabited α] {tm : Transition l α}

private def StateSub (s1 s2 : SearchState l α) : Prop :=
  (∀ pc ∈ s1.partialConfigs, pc ∈ s2.partialConfigs) ∧
  (∀ ng ∈ s1.leftNGrams, ng ∈ s2.leftNGrams) ∧
  (∀ ng ∈ s1.rightNGrams, ng ∈ s2.rightNGrams)

omit [DecidableEq α] [Inhabited α] in
private lemma StateSub.trans {s1 s2 s3 : SearchState l α}
    (h1 : StateSub s1 s2) (h2 : StateSub s2 s3) : StateSub s1 s3 :=
  ⟨fun _ h => h2.1 _ (h1.1 _ h), fun _ h => h2.2.1 _ (h1.2.1 _ h),
   fun _ h => h2.2.2 _ (h1.2.2 _ h)⟩

private def RoundPreserves (state : SearchState l α) : RoundResult l α → Prop
  | .closed finalState => StateSub state finalState
  | .restart _ restartState =>
      StateSub state restartState ∧ restartState.frontier = restartState.partialConfigs.toList
  | .haltingEdge | .timeout => True

omit [DecidableEq α] [Inhabited α] in
private lemma RoundPreserves.of_sub {s1 s2 : SearchState l α} {r : RoundResult l α}
    (h1 : StateSub s1 s2) (h2 : RoundPreserves s2 r) : RoundPreserves s1 r := by
  cases r with
  | closed _ => exact h1.trans h2
  | restart _ _ => exact ⟨h1.trans h2.1, h2.2⟩
  | haltingEdge | timeout => trivial

private lemma runRound_preserves :
    ∀ (bound : ℕ) (state : SearchState l α) (changed : Bool),
      RoundPreserves state (runRound tm bound state changed)
  | 0, state, changed => by
      cases hfrontier : state.frontier with
      | nil => cases changed <;> simp [runRound, hfrontier, RoundPreserves, StateSub]
      | cons _ _ => simp [runRound, hfrontier, RoundPreserves]
  | bound + 1, state, changed => by
      cases hfrontier : state.frontier with
      | nil => cases changed <;> simp [runRound, hfrontier, RoundPreserves, StateSub]
      | cons hd tl =>
          unfold runRound
          rw [hfrontier]; dsimp only
          cases hstep : stepPartialConfig tm state.leftNGrams state.rightNGrams hd with
          | haltingEdge => trivial
          | advanced expansion =>
              dsimp only
              exact RoundPreserves.of_sub
                ⟨fun _ h => mem_addSuccessors_known_of_mem h,
                 fun _ h => mem_insertAllIfNew_of_mem h,
                 fun _ h => mem_insertAllIfNew_of_mem h⟩
                (runRound_preserves bound _ _)

private lemma runRound_closed_invariants :
    ∀ {remaining : ℕ} {state finalState : SearchState l α} {changed : Bool},
      runRound tm remaining state changed = .closed finalState →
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
          cases hstep : stepPartialConfig tm state.leftNGrams state.rightNGrams hd with
          | haltingEdge => rw [hstep] at hRound; cases hRound
          | advanced expansion =>
              rw [hstep] at hRound; dsimp only at hRound
              obtain ⟨hch', hl', hr'⟩ := runRound_closed_invariants hRound
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at hch'
              obtain ⟨⟨⟨hch, _⟩, hls⟩, hrs⟩ := hch'
              exact ⟨hch, (insertAllIfNew_eq_of_size_eq hls).symm.trans hl',
                (insertAllIfNew_eq_of_size_eq hrs).symm.trans hr'⟩

/-- A closed `runRound` preserves previously known partial configurations. -/
lemma runRound_closed_preserves_partialConfig_mem
    {bound : ℕ} {state finalState : SearchState l α} {changed : Bool}
    {pc : PartialConfig l α}
    (hRound : runRound tm bound state changed = .closed finalState)
    (hpc : pc ∈ state.partialConfigs) :
    pc ∈ finalState.partialConfigs := by
  have h := runRound_preserves (tm := tm) bound state changed
  rw [hRound] at h; exact h.1 pc hpc

/-- A closed `runRound` preserves previously known left `n`-grams. -/
lemma runRound_closed_preserves_leftNGram_mem
    {bound : ℕ} {state finalState : SearchState l α} {changed : Bool}
    {ng : Array α}
    (hRound : runRound tm bound state changed = .closed finalState)
    (hng : ng ∈ state.leftNGrams) :
    ng ∈ finalState.leftNGrams := by
  have h := runRound_preserves (tm := tm) bound state changed
  rw [hRound] at h; exact h.2.1 ng hng

/-- A closed `runRound` preserves previously known right `n`-grams. -/
lemma runRound_closed_preserves_rightNGram_mem
    {bound : ℕ} {state finalState : SearchState l α} {changed : Bool}
    {ng : Array α}
    (hRound : runRound tm bound state changed = .closed finalState)
    (hng : ng ∈ state.rightNGrams) :
    ng ∈ finalState.rightNGrams := by
  have h := runRound_preserves (tm := tm) bound state changed
  rw [hRound] at h; exact h.2.2 ng hng

/-- A restarting `runRound` preserves previously known partial configurations. -/
lemma runRound_restart_preserves_partialConfig_mem
    {bound remaining : ℕ} {state restartState : SearchState l α} {changed : Bool}
    {pc : PartialConfig l α}
    (hRound : runRound tm bound state changed = .restart remaining restartState)
    (hpc : pc ∈ state.partialConfigs) :
    pc ∈ restartState.partialConfigs := by
  have h := runRound_preserves (tm := tm) bound state changed
  rw [hRound] at h; exact h.1.1 pc hpc

/-- A restarting `runRound` preserves previously known left `n`-grams. -/
lemma runRound_restart_preserves_leftNGram_mem
    {bound remaining : ℕ} {state restartState : SearchState l α} {changed : Bool}
    {ng : Array α}
    (hRound : runRound tm bound state changed = .restart remaining restartState)
    (hng : ng ∈ state.leftNGrams) :
    ng ∈ restartState.leftNGrams := by
  have h := runRound_preserves (tm := tm) bound state changed
  rw [hRound] at h; exact h.1.2.1 ng hng

/-- A restarting `runRound` preserves previously known right `n`-grams. -/
lemma runRound_restart_preserves_rightNGram_mem
    {bound remaining : ℕ} {state restartState : SearchState l α} {changed : Bool}
    {ng : Array α}
    (hRound : runRound tm bound state changed = .restart remaining restartState)
    (hng : ng ∈ state.rightNGrams) :
    ng ∈ restartState.rightNGrams := by
  have h := runRound_preserves (tm := tm) bound state changed
  rw [hRound] at h; exact h.1.2.2 ng hng

/-- A `runRound` result can only be `.closed` if its `changed` flag is false. -/
lemma runRound_closed_changed_false
    {remaining : ℕ} {state finalState : SearchState l α} {changed : Bool}
    (hRound : runRound tm remaining state changed = .closed finalState) :
    changed = false :=
  (runRound_closed_invariants hRound).1

/-- Closed rounds do not change the left `n`-gram set. -/
lemma runRound_closed_leftNGrams_eq
    {remaining : ℕ} {state finalState : SearchState l α} {changed : Bool}
    (hRound : runRound tm remaining state changed = .closed finalState) :
    state.leftNGrams = finalState.leftNGrams :=
  (runRound_closed_invariants hRound).2.1

/-- Closed rounds do not change the right `n`-gram set. -/
lemma runRound_closed_rightNGrams_eq
    {remaining : ℕ} {state finalState : SearchState l α} {changed : Bool}
    (hRound : runRound tm remaining state changed = .closed finalState) :
    state.rightNGrams = finalState.rightNGrams :=
  (runRound_closed_invariants hRound).2.2

/-- Any restart state returned by `runRound` has a full frontier. -/
lemma runRound_restart_has_fullFrontier
    {bound remaining : ℕ} {state restartState : SearchState l α} {changed : Bool}
    (hRound : runRound tm bound state changed = .restart remaining restartState) :
    restartState.frontier = restartState.partialConfigs.toList := by
  have h := runRound_preserves (tm := tm) bound state changed
  rw [hRound] at h; exact h.2

/-! ### `runSearchOuter` / `runSearch` -/

/-- A closed `runSearchOuter` arises from a final round with full frontier. -/
lemma runSearchOuter_closed_extract_finalRound :
    ∀ {rounds remaining : ℕ} {state finalState : SearchState l α},
      state.frontier = state.partialConfigs.toList →
      runSearchOuter tm rounds remaining state = .closed finalState →
      ∃ remaining' state',
        runRound tm remaining' state' false = .closed finalState ∧
        state'.frontier = state'.partialConfigs.toList
  | 0, _, _, _, _, hSearch => by cases hSearch
  | rounds + 1, remaining, state, finalState, hfrontier, hSearch => by
      unfold runSearchOuter at hSearch
      cases hRound : runRound tm remaining state false with
      | closed roundState =>
          rw [hRound] at hSearch; cases hSearch; exact ⟨remaining, state, hRound, hfrontier⟩
      | haltingEdge | timeout =>
          rw [hRound] at hSearch; cases hSearch
      | restart remaining' restartState =>
          rw [hRound] at hSearch
          exact runSearchOuter_closed_extract_finalRound
            (runRound_restart_has_fullFrontier (tm := tm) hRound) hSearch

private lemma runSearchOuter_preserves :
    ∀ {rounds remaining : ℕ} {state finalState : SearchState l α},
      runSearchOuter tm rounds remaining state = .closed finalState → StateSub state finalState
  | 0, _, _, _, h => by cases h
  | rounds + 1, remaining, state, finalState, h => by
      unfold runSearchOuter at h
      have hp := runRound_preserves (tm := tm) remaining state false
      cases hRound : runRound tm remaining state false with
      | closed roundState =>
          rw [hRound] at h hp; cases h; exact hp
      | haltingEdge | timeout =>
          rw [hRound] at h; cases h
      | restart remaining' restartState =>
          rw [hRound] at h hp
          exact hp.1.trans (runSearchOuter_preserves h)

/-- A closed `runSearchOuter` preserves previously known partial configurations. -/
lemma runSearchOuter_closed_preserves_partialConfig_mem
    {rounds remaining : ℕ} {state finalState : SearchState l α} {pc : PartialConfig l α}
    (hSearch : runSearchOuter tm rounds remaining state = .closed finalState)
    (hpc : pc ∈ state.partialConfigs) :
    pc ∈ finalState.partialConfigs :=
  (runSearchOuter_preserves hSearch).1 pc hpc

/-- A closed `runSearchOuter` preserves previously known left `n`-grams. -/
lemma runSearchOuter_closed_preserves_leftNGram_mem
    {rounds remaining : ℕ} {state finalState : SearchState l α} {ng : Array α}
    (hSearch : runSearchOuter tm rounds remaining state = .closed finalState)
    (hng : ng ∈ state.leftNGrams) :
    ng ∈ finalState.leftNGrams :=
  (runSearchOuter_preserves hSearch).2.1 ng hng

/-- A closed `runSearchOuter` preserves previously known right `n`-grams. -/
lemma runSearchOuter_closed_preserves_rightNGram_mem
    {rounds remaining : ℕ} {state finalState : SearchState l α} {ng : Array α}
    (hSearch : runSearchOuter tm rounds remaining state = .closed finalState)
    (hng : ng ∈ state.rightNGrams) :
    ng ∈ finalState.rightNGrams :=
  (runSearchOuter_preserves hSearch).2.2 ng hng

/-- A closed `runSearch` arises from a final round with full frontier. -/
lemma runSearch_closed_extract_finalRound
    {bound : ℕ} {state finalState : SearchState l α}
    (hfrontier : state.frontier = state.partialConfigs.toList)
    (hSearch : runSearch tm bound state = .closed finalState) :
    ∃ remaining state',
      runRound tm remaining state' false = .closed finalState ∧
      state'.frontier = state'.partialConfigs.toList :=
  runSearchOuter_closed_extract_finalRound hfrontier hSearch

/-- A closed `runSearch` preserves previously known partial configurations. -/
lemma runSearch_closed_preserves_partialConfig_mem
    {bound : ℕ} {state finalState : SearchState l α} {pc : PartialConfig l α}
    (hSearch : runSearch tm bound state = .closed finalState)
    (hpc : pc ∈ state.partialConfigs) :
    pc ∈ finalState.partialConfigs :=
  runSearchOuter_closed_preserves_partialConfig_mem hSearch hpc

/-- A closed `runSearch` preserves previously known left `n`-grams. -/
lemma runSearch_closed_preserves_leftNGram_mem
    {bound : ℕ} {state finalState : SearchState l α} {ng : Array α}
    (hSearch : runSearch tm bound state = .closed finalState)
    (hng : ng ∈ state.leftNGrams) :
    ng ∈ finalState.leftNGrams :=
  runSearchOuter_closed_preserves_leftNGram_mem hSearch hng

/-- A closed `runSearch` preserves previously known right `n`-grams. -/
lemma runSearch_closed_preserves_rightNGram_mem
    {bound : ℕ} {state finalState : SearchState l α} {ng : Array α}
    (hSearch : runSearch tm bound state = .closed finalState)
    (hng : ng ∈ state.rightNGrams) :
    ng ∈ finalState.rightNGrams :=
  runSearchOuter_closed_preserves_rightNGram_mem hSearch hng

/-! ### Fixpoint completeness of a closed round -/

/-- A closed round processes every configuration pending in the frontier or yet to be added. -/
lemma runRound_closed_fixpoint_of_frontier_or_new :
    ∀ {remaining : ℕ} {state finalState : SearchState l α} {changed : Bool}
      (_ : runRound tm remaining state changed = .closed finalState)
      {pc : PartialConfig l α}
      (_ : pc ∈ state.frontier ∨ (pc ∈ finalState.partialConfigs ∧ pc ∉ state.partialConfigs)),
      ∃ expansion,
        stepPartialConfig tm finalState.leftNGrams finalState.rightNGrams pc = .advanced expansion ∧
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
          cases hstep : stepPartialConfig tm state.leftNGrams state.rightNGrams hd with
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

/-- A closed round started from a full frontier yields a fixpoint for every final config. -/
lemma runRound_closed_fixpoint_of_fullFrontier
    {remaining : ℕ} {state finalState : SearchState l α}
    (hRound : runRound tm remaining state false = .closed finalState)
    (hfrontier : state.frontier = state.partialConfigs.toList)
    {pc : PartialConfig l α} (hpc : pc ∈ finalState.partialConfigs) :
    ∃ expansion,
      stepPartialConfig tm finalState.leftNGrams finalState.rightNGrams pc = .advanced expansion ∧
      (∀ ng ∈ expansion.leftNGrams, ng ∈ finalState.leftNGrams) ∧
      (∀ ng ∈ expansion.rightNGrams, ng ∈ finalState.rightNGrams) ∧
      (∀ pc' ∈ expansion.successors, pc' ∈ finalState.partialConfigs) :=
  runRound_closed_fixpoint_of_frontier_or_new (tm := tm) hRound <|
    if hknown : pc ∈ state.partialConfigs then
      Or.inl (hfrontier ▸ Array.mem_toList_iff.mpr hknown)
    else
      Or.inr ⟨hpc, hknown⟩

/-- Any stored partial configuration is a one-step fixpoint in the final closed search state. -/
lemma partialConfig_fixpoint_of_closedResult
    {bound : ℕ} {state finalState : SearchState l α}
    (hfrontier : state.frontier = state.partialConfigs.toList)
    (hSearch : runSearch tm bound state = .closed finalState)
    {pc : PartialConfig l α} (hpc : pc ∈ finalState.partialConfigs) :
    ∃ expansion,
      stepPartialConfig tm finalState.leftNGrams finalState.rightNGrams pc = .advanced expansion ∧
      (∀ ng ∈ expansion.leftNGrams, ng ∈ finalState.leftNGrams) ∧
      (∀ ng ∈ expansion.rightNGrams, ng ∈ finalState.rightNGrams) ∧
      (∀ pc' ∈ expansion.successors, pc' ∈ finalState.partialConfigs) := by
  obtain ⟨remaining, state', hRound, hfrontier'⟩ :=
    runSearch_closed_extract_finalRound hfrontier hSearch
  exact runRound_closed_fixpoint_of_fullFrontier hRound hfrontier' hpc

end NGramCPS.Generic
