import Busybeaver.Deciders.NGramCPS.SearchLemmas

open TM

namespace NGramCPS

/-- `insertAllIfNew` never removes elements already present in its base array. -/
lemma mem_insertAllIfNew_of_mem [DecidableEq α] {base extra : Array α} {x : α}
    (hx : x ∈ base) :
    x ∈ insertAllIfNew base extra := by
  unfold insertAllIfNew
  induction extra.toList generalizing base with
  | nil => exact hx
  | cons a rest IH => exact IH (mem_insertIfNew_of_mem hx)

/-- `addSuccessors` never removes a partial configuration that was already known. -/
lemma mem_addSuccessors_known_of_mem {known : Array (PartialConfig l s)}
    {frontier : List (PartialConfig l s)} {successors : Array (PartialConfig l s)}
    {x : PartialConfig l s} (hx : x ∈ known) :
    x ∈ (addSuccessors known frontier successors).1 := by
  unfold addSuccessors
  induction successors.toList generalizing known frontier with
  | nil => exact hx
  | cons cfg rest IH =>
      by_cases hcfg : cfg ∈ known
      · simpa [hcfg] using IH (known := known) (frontier := frontier) hx
      · simpa [hcfg] using
          IH (known := known.push cfg) (frontier := cfg :: frontier) (Array.mem_push_of_mem cfg hx)

/-- `addSuccessors` never removes an element already present in the frontier list. -/
lemma mem_addSuccessors_frontier_of_mem {known : Array (PartialConfig l s)}
    {frontier : List (PartialConfig l s)} {successors : Array (PartialConfig l s)}
    {x : PartialConfig l s} (hx : x ∈ frontier) :
    x ∈ (addSuccessors known frontier successors).2 := by
  unfold addSuccessors
  induction successors.toList generalizing known frontier with
  | nil => exact hx
  | cons cfg rest IH =>
      by_cases hcfg : cfg ∈ known
      · simpa [hcfg] using IH (known := known) (frontier := frontier) hx
      · simpa [hcfg] using
          IH (known := known.push cfg) (frontier := cfg :: frontier) (List.mem_cons_of_mem cfg hx)

private def StateSub (s1 s2 : SearchState l s) : Prop :=
  (∀ pc ∈ s1.partialConfigs, pc ∈ s2.partialConfigs) ∧
  (∀ ng ∈ s1.leftNGrams, ng ∈ s2.leftNGrams) ∧
  (∀ ng ∈ s1.rightNGrams, ng ∈ s2.rightNGrams)

private lemma StateSub.refl (st : SearchState l s) : StateSub st st :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

private lemma StateSub.trans {s1 s2 s3 : SearchState l s}
    (h1 : StateSub s1 s2) (h2 : StateSub s2 s3) : StateSub s1 s3 :=
  ⟨fun _ h => h2.1 _ (h1.1 _ h), fun _ h => h2.2.1 _ (h1.2.1 _ h),
   fun _ h => h2.2.2 _ (h1.2.2 _ h)⟩

private def RoundPreserves (state : SearchState l s) : RoundResult l s → Prop
  | .closed finalState => StateSub state finalState
  | .restart _ restartState => StateSub state restartState
  | .haltingEdge | .timeout => True

private lemma RoundPreserves.of_sub {s1 s2 : SearchState l s} {r : RoundResult l s}
    (h1 : StateSub s1 s2) (h2 : RoundPreserves s2 r) : RoundPreserves s1 r := by
  cases r with
  | closed _ => exact h1.trans h2
  | restart _ _ => exact h1.trans h2
  | haltingEdge | timeout => trivial

private lemma runRound_preserves :
    ∀ (bound : ℕ) (state : SearchState l s) (changed : Bool),
      RoundPreserves state (runRound M bound state changed)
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
          cases hstep : stepPartialConfig M state.leftNGrams state.rightNGrams hd with
          | haltingEdge => trivial
          | advanced expansion =>
              dsimp only
              exact RoundPreserves.of_sub
                ⟨fun _ h => mem_addSuccessors_known_of_mem h,
                 fun _ h => mem_insertAllIfNew_of_mem h,
                 fun _ h => mem_insertAllIfNew_of_mem h⟩
                (runRound_preserves bound _ _)

/-- A closed `runRound` preserves previously known partial configurations. -/
lemma runRound_closed_preserves_partialConfig_mem
    {bound : ℕ} {state finalState : SearchState l s} {changed : Bool}
    {pc : PartialConfig l s}
    (hRound : runRound M bound state changed = .closed finalState)
    (hpc : pc ∈ state.partialConfigs) :
    pc ∈ finalState.partialConfigs := by
  have h := runRound_preserves (M := M) bound state changed
  rw [hRound] at h; exact h.1 pc hpc

/-- A closed `runRound` preserves previously known left `n`-grams. -/
lemma runRound_closed_preserves_leftNGram_mem
    {bound : ℕ} {state finalState : SearchState l s} {changed : Bool}
    {ng : NGram s}
    (hRound : runRound M bound state changed = .closed finalState)
    (hng : ng ∈ state.leftNGrams) :
    ng ∈ finalState.leftNGrams := by
  have h := runRound_preserves (M := M) bound state changed
  rw [hRound] at h; exact h.2.1 ng hng

/-- A closed `runRound` preserves previously known right `n`-grams. -/
lemma runRound_closed_preserves_rightNGram_mem
    {bound : ℕ} {state finalState : SearchState l s} {changed : Bool}
    {ng : NGram s}
    (hRound : runRound M bound state changed = .closed finalState)
    (hng : ng ∈ state.rightNGrams) :
    ng ∈ finalState.rightNGrams := by
  have h := runRound_preserves (M := M) bound state changed
  rw [hRound] at h; exact h.2.2 ng hng

/-- A restarting `runRound` preserves previously known partial configurations. -/
lemma runRound_restart_preserves_partialConfig_mem
    {bound remaining : ℕ} {state restartState : SearchState l s} {changed : Bool}
    {pc : PartialConfig l s}
    (hRound : runRound M bound state changed = .restart remaining restartState)
    (hpc : pc ∈ state.partialConfigs) :
    pc ∈ restartState.partialConfigs := by
  have h := runRound_preserves (M := M) bound state changed
  rw [hRound] at h; exact h.1 pc hpc

/-- A restarting `runRound` preserves previously known left `n`-grams. -/
lemma runRound_restart_preserves_leftNGram_mem
    {bound remaining : ℕ} {state restartState : SearchState l s} {changed : Bool}
    {ng : NGram s}
    (hRound : runRound M bound state changed = .restart remaining restartState)
    (hng : ng ∈ state.leftNGrams) :
    ng ∈ restartState.leftNGrams := by
  have h := runRound_preserves (M := M) bound state changed
  rw [hRound] at h; exact h.2.1 ng hng

/-- A restarting `runRound` preserves previously known right `n`-grams. -/
lemma runRound_restart_preserves_rightNGram_mem
    {bound remaining : ℕ} {state restartState : SearchState l s} {changed : Bool}
    {ng : NGram s}
    (hRound : runRound M bound state changed = .restart remaining restartState)
    (hng : ng ∈ state.rightNGrams) :
    ng ∈ restartState.rightNGrams := by
  have h := runRound_preserves (M := M) bound state changed
  rw [hRound] at h; exact h.2.2 ng hng

private lemma runSearchOuter_preserves :
    ∀ {rounds remaining : ℕ} {state finalState : SearchState l s},
      runSearchOuter M rounds remaining state = .closed finalState → StateSub state finalState
  | 0, _, _, _, h => by cases h
  | rounds + 1, remaining, state, finalState, h => by
      unfold runSearchOuter at h
      have hp := runRound_preserves (M := M) remaining state false
      cases hRound : runRound M remaining state false with
      | closed roundState =>
          rw [hRound] at h hp; cases h; exact hp
      | haltingEdge | timeout =>
          rw [hRound] at h; cases h
      | restart remaining' restartState =>
          rw [hRound] at h hp
          exact hp.trans (runSearchOuter_preserves h)

/-- Successful `runSearchOuter` preserves previously known partial configurations. -/
lemma runSearchOuter_closed_preserves_partialConfig_mem
    {rounds remaining : ℕ} {state finalState : SearchState l s} {pc : PartialConfig l s}
    (hSearch : runSearchOuter M rounds remaining state = .closed finalState)
    (hpc : pc ∈ state.partialConfigs) :
    pc ∈ finalState.partialConfigs :=
  (runSearchOuter_preserves hSearch).1 pc hpc

/-- Successful `runSearchOuter` preserves previously known left `n`-grams. -/
lemma runSearchOuter_closed_preserves_leftNGram_mem
    {rounds remaining : ℕ} {state finalState : SearchState l s} {ng : NGram s}
    (hSearch : runSearchOuter M rounds remaining state = .closed finalState)
    (hng : ng ∈ state.leftNGrams) :
    ng ∈ finalState.leftNGrams :=
  (runSearchOuter_preserves hSearch).2.1 ng hng

/-- Successful `runSearchOuter` preserves previously known right `n`-grams. -/
lemma runSearchOuter_closed_preserves_rightNGram_mem
    {rounds remaining : ℕ} {state finalState : SearchState l s} {ng : NGram s}
    (hSearch : runSearchOuter M rounds remaining state = .closed finalState)
    (hng : ng ∈ state.rightNGrams) :
    ng ∈ finalState.rightNGrams :=
  (runSearchOuter_preserves hSearch).2.2 ng hng

/-- Successful `runSearch` preserves previously known partial configurations. -/
lemma runSearch_closed_preserves_partialConfig_mem
    (cfg : NGramCPSConfig) {finalState : SearchState l s} {pc : PartialConfig l s}
    (hSearch : runSearch M cfg.bound (initialState cfg) = .closed finalState)
    (hpc : pc ∈ (initialState (l := l) (s := s) cfg).partialConfigs) :
    pc ∈ finalState.partialConfigs :=
  runSearchOuter_closed_preserves_partialConfig_mem (M := M) hSearch hpc

/-- Successful `runSearch` preserves previously known left `n`-grams. -/
lemma runSearch_closed_preserves_leftNGram_mem
    (cfg : NGramCPSConfig) {finalState : SearchState l s} {ng : NGram s}
    (hSearch : runSearch M cfg.bound (initialState cfg) = .closed finalState)
    (hng : ng ∈ (initialState (l := l) (s := s) cfg).leftNGrams) :
    ng ∈ finalState.leftNGrams :=
  runSearchOuter_closed_preserves_leftNGram_mem (M := M) hSearch hng

/-- Successful `runSearch` preserves previously known right `n`-grams. -/
lemma runSearch_closed_preserves_rightNGram_mem
    (cfg : NGramCPSConfig) {finalState : SearchState l s} {ng : NGram s}
    (hSearch : runSearch M cfg.bound (initialState cfg) = .closed finalState)
    (hng : ng ∈ (initialState (l := l) (s := s) cfg).rightNGrams) :
    ng ∈ finalState.rightNGrams :=
  runSearchOuter_closed_preserves_rightNGram_mem (M := M) hSearch hng

end NGramCPS
