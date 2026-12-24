/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: sness
-/
import RegexNFA.Basic

/-!
# Correctness of Thompson's Construction: Star (Kleene Closure) Case

We prove that `(star P).toεNFA.accepts = P.toεNFA.accepts∗`.
-/

open Set Computability

variable {α : Type*} [DecidableEq α]

namespace RegularExpression

/-! ### Unfolding lemmas -/

@[simp] theorem star_toRegexNFA_start (P : RegularExpression α) :
    (star P).toRegexNFA.start = P.toRegexNFA.bound := by simp [toRegexNFA]

@[simp] theorem star_toRegexNFA_accept (P : RegularExpression α) :
    (star P).toRegexNFA.accept = P.toRegexNFA.bound + 1 := by simp [toRegexNFA]

@[simp] theorem star_toRegexNFA_bound (P : RegularExpression α) :
    (star P).toRegexNFA.bound = P.toRegexNFA.bound + 2 := by simp [toRegexNFA]

/-! ### Step inclusion and path lifting -/

theorem star_step_includes_p {P : RegularExpression α}
    {s : ℕ} {c : Option α} (hs : s < P.toRegexNFA.bound) :
    P.toRegexNFA.step s c ⊆ (star P).toRegexNFA.step s c := by
  intro t ht
  change t ∈ (star P).toRegexNFA.step s c
  dsimp only [toRegexNFA]
  rw [if_neg (by intro ⟨h, _⟩; omega)]
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa]; left; exact ht
  · rw [if_neg hpa, if_pos hs]; exact ht

theorem lift_p_path_star {P : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : P.toRegexNFA.toεNFA.IsPath s t x)
    (hs : s < P.toRegexNFA.bound) :
    (star P).toRegexNFA.toεNFA.IsPath s t x := by
  induction hpath with
  | nil => exact εNFA.IsPath.nil _
  | cons t' s' u a x hmem _hpath ih =>
    exact εNFA.IsPath.cons t' s' u a x
      (star_step_includes_p hs hmem) (ih (P.toRegexNFA.step_lt s' a t' hmem))

/-! ### Step function point lemmas -/

private theorem star_step_newStart_to_pstart (P : RegularExpression α) :
    P.toRegexNFA.start ∈
      (star P).toRegexNFA.step P.toRegexNFA.bound none := by
  change _ ∈ (star P).toRegexNFA.step _ _; dsimp only [toRegexNFA]
  rw [if_pos ⟨rfl, rfl⟩]; exact Set.mem_insert _ _

private theorem star_step_newStart_to_accept (P : RegularExpression α) :
    (P.toRegexNFA.bound + 1) ∈
      (star P).toRegexNFA.step P.toRegexNFA.bound none := by
  change _ ∈ (star P).toRegexNFA.step _ _; dsimp only [toRegexNFA]
  rw [if_pos ⟨rfl, rfl⟩]; exact Set.mem_insert_of_mem _ rfl

private theorem star_step_paccept_to_pstart (P : RegularExpression α) :
    P.toRegexNFA.start ∈
      (star P).toRegexNFA.step P.toRegexNFA.accept none := by
  change _ ∈ (star P).toRegexNFA.step _ _; dsimp only [toRegexNFA]
  rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)]
  rw [if_pos ⟨rfl, rfl⟩]; right; left; rfl

private theorem star_step_paccept_to_newAccept (P : RegularExpression α) :
    (P.toRegexNFA.bound + 1) ∈
      (star P).toRegexNFA.step P.toRegexNFA.accept none := by
  change _ ∈ (star P).toRegexNFA.step _ _; dsimp only [toRegexNFA]
  rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)]
  rw [if_pos ⟨rfl, rfl⟩]; right; right; rfl

/-! ### Backward: P∗ → star accepts -/

-- Build a looping path for a list of words, each accepted by P.
-- Path goes: p.accept →ε→ p.start →[w₁]→ p.accept →ε→ p.start →[w₂]→ ... →ε→ newAccept
-- Input: we are at p.accept after processing previous words.
-- The path is [none, ...xw₁..., none, ...xw₂..., ..., none]
-- where the last none exits to newAccept.
private theorem star_loop_from_accept (P : RegularExpression α)
    (L : List (List α))
    (hL : ∀ y ∈ L, y ∈ P.toεNFA.accepts) :
    ∃ x' : List (Option α), x'.reduceOption = L.flatten ∧
      (star P).toRegexNFA.toεNFA.IsPath
        P.toRegexNFA.accept (P.toRegexNFA.bound + 1)
        (none :: x') := by
  induction L with
  | nil =>
    -- Exit: p.accept →ε→ newAccept
    exact ⟨[], rfl, εNFA.IsPath.cons _ _ _ none []
      (star_step_paccept_to_newAccept P) (εNFA.IsPath.nil _)⟩
  | cons y L' ih =>
    -- Get recursive result for L'
    have hL' : ∀ z ∈ L', z ∈ P.toεNFA.accepts :=
      fun z hz => hL z (List.mem_cons_of_mem _ hz)
    obtain ⟨x'_rest, hred_rest, hpath_rest⟩ := ih hL'
    -- Get P-path for y
    have hy : y ∈ P.toεNFA.accepts := hL y (by simp)
    rw [εNFA.mem_accepts_iff_exists_path] at hy
    obtain ⟨s₁, s₂, xy, hs₁, hs₂, hredy, hpathy⟩ := hy
    have hs₁_eq : s₁ = P.toRegexNFA.start := hs₁
    have hs₂_eq : s₂ = P.toRegexNFA.accept := hs₂
    subst hs₁_eq; subst hs₂_eq
    -- Lift y's path to star automaton
    have hliftedy := lift_p_path_star hpathy P.toRegexNFA.start_lt
    -- Build: p.accept →ε→ p.start →[xy]→ p.accept →[none :: x'_rest]→ newAccept
    refine ⟨xy ++ none :: x'_rest, ?_, ?_⟩
    · -- reduceOption
      simp only [List.reduceOption, List.filterMap_append, List.filterMap_cons,
        List.flatten_cons]
      rw [← hredy, ← hred_rest]
      simp [List.reduceOption, List.filterMap_append]
    · -- Path: p.accept →ε→ p.start →[xy]→ p.accept →[none :: x'_rest]→ newAccept
      apply εNFA.IsPath.cons P.toRegexNFA.start _ _ none (xy ++ none :: x'_rest)
      · exact star_step_paccept_to_pstart P
      · rw [εNFA.isPath_append]
        exact ⟨P.toRegexNFA.accept, hliftedy, hpath_rest⟩

-- Main backward theorem
theorem star_backward {P : RegularExpression α} {x : List α}
    (hx : x ∈ P.toεNFA.accepts∗) :
    x ∈ (star P).toεNFA.accepts := by
  rw [Language.mem_kstar] at hx
  obtain ⟨L, rfl, hL⟩ := hx
  rw [εNFA.mem_accepts_iff_exists_path]
  rcases L with _ | ⟨y, L'⟩
  · -- L = []: accept empty string. newStart →ε→ newAccept
    refine ⟨P.toRegexNFA.bound, P.toRegexNFA.bound + 1, [none], ?_, ?_, rfl, ?_⟩
    · show _ ∈ {(star P).toRegexNFA.start}; rw [star_toRegexNFA_start]; rfl
    · show _ ∈ {(star P).toRegexNFA.accept}; rw [star_toRegexNFA_accept]; rfl
    · exact εNFA.IsPath.cons _ _ _ none []
        (star_step_newStart_to_accept P) (εNFA.IsPath.nil _)
  · -- L = y :: L'
    -- Get P-path for y
    have hy : y ∈ P.toεNFA.accepts := hL y (by simp)
    rw [εNFA.mem_accepts_iff_exists_path] at hy
    obtain ⟨s₁, s₂, xy, hs₁, hs₂, hredy, hpathy⟩ := hy
    have hs₁_eq : s₁ = P.toRegexNFA.start := hs₁
    have hs₂_eq : s₂ = P.toRegexNFA.accept := hs₂
    subst hs₁_eq; subst hs₂_eq
    -- Lift y's path
    have hliftedy := lift_p_path_star hpathy P.toRegexNFA.start_lt
    -- Get loop path for L' from p.accept
    have hL' : ∀ z ∈ L', z ∈ P.toεNFA.accepts :=
      fun z hz => hL z (List.mem_cons_of_mem _ hz)
    obtain ⟨x'_rest, hred_rest, hpath_rest⟩ := star_loop_from_accept P L' hL'
    -- Full path: newStart →ε→ p.start →[xy]→ p.accept →[none :: x'_rest]→ newAccept
    refine ⟨P.toRegexNFA.bound, P.toRegexNFA.bound + 1,
           none :: xy ++ none :: x'_rest, ?_, ?_, ?_, ?_⟩
    · show _ ∈ {(star P).toRegexNFA.start}; rw [star_toRegexNFA_start]; rfl
    · show _ ∈ {(star P).toRegexNFA.accept}; rw [star_toRegexNFA_accept]; rfl
    · -- reduceOption
      simp only [List.reduceOption, List.filterMap_cons, List.filterMap_append,
        List.flatten_cons]
      rw [← hredy, ← hred_rest]
      simp [List.reduceOption, List.filterMap_append]
    · -- Path: newStart →ε→ p.start →[xy]→ p.accept →[none :: x'_rest]→ newAccept
      show (star P).toRegexNFA.toεNFA.IsPath _ _ _
      have h1 : (star P).toRegexNFA.toεNFA.IsPath
          P.toRegexNFA.start (P.toRegexNFA.bound + 1)
          (xy ++ none :: x'_rest) := by
        rw [εNFA.isPath_append]
        exact ⟨P.toRegexNFA.accept, hliftedy, hpath_rest⟩
      exact εNFA.IsPath.cons _ _ _ none _
        (star_step_newStart_to_pstart P) h1

/-! ### Forward direction -/

-- Step analysis: for s < p.bound, star.step s c targets are either
-- < p.bound (P-internal or loop-back) or = newAccept (exit)
private theorem star_step_exit {P : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs : s < P.toRegexNFA.bound)
    (hmem : t ∈ (star P).toRegexNFA.step s c)
    (ht : P.toRegexNFA.bound ≤ t) :
    s = P.toRegexNFA.accept ∧ c = none ∧ t = P.toRegexNFA.bound + 1 := by
  change t ∈ (star P).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  rw [if_neg (by intro ⟨h, _⟩; omega)] at hmem
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa] at hmem
    rcases hmem with hmem | hmem
    · have := P.toRegexNFA.step_lt _ _ _ hmem; omega
    · rcases hmem with rfl | rfl
      · have := P.toRegexNFA.start_lt; omega
      · exact ⟨hpa.1, hpa.2, rfl⟩
  · rw [if_neg hpa, if_pos hs] at hmem
    have := P.toRegexNFA.step_lt _ _ _ hmem; omega

-- newAccept is dead
private theorem star_newAccept_dead (P : RegularExpression α) (c : Option α) :
    (star P).toRegexNFA.step (P.toRegexNFA.bound + 1) c = ∅ := by
  change (star P).toRegexNFA.step _ c = ∅
  dsimp only [toRegexNFA]
  rw [if_neg (by omega)]
  rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)]
  rw [if_neg (by omega)]

private theorem star_path_from_newAccept_aux {P : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (h : (star P).toRegexNFA.toεNFA.IsPath s t x)
    (hs : s = P.toRegexNFA.bound + 1) :
    t = P.toRegexNFA.bound + 1 ∧ x = [] := by
  induction h with
  | nil => exact ⟨hs, rfl⟩
  | cons t' _ _ a _ hmem _ _ =>
    subst hs
    have hmem' : t' ∈ (star P).toRegexNFA.step _ a := hmem
    rw [star_newAccept_dead P a] at hmem'
    exact hmem'.elim

-- For P-range paths: step that stays in range is a P-step
private theorem star_step_in_p {P : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs : s < P.toRegexNFA.bound)
    (hmem : t ∈ (star P).toRegexNFA.step s c)
    (ht : t < P.toRegexNFA.bound)
    -- Extra condition: not a loop-back (not from p.accept ε to p.start)
    (hno_loop : ¬(s = P.toRegexNFA.accept ∧ c = none ∧
        t = P.toRegexNFA.start ∧ t ∉ P.toRegexNFA.step s c)) :
    t ∈ P.toRegexNFA.step s c := by
  change t ∈ (star P).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  rw [if_neg (by intro ⟨h, _⟩; omega)] at hmem
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa] at hmem
    rcases hmem with hmem | hmem
    · exact hmem
    · rcases hmem with rfl | rfl
      · -- t = p.start: either from p.step or from extra
        by_contra h_not_in_pstep
        exact hno_loop ⟨hpa.1, hpa.2, rfl, h_not_in_pstep⟩
      · -- t = newAccept = p.bound + 1, contradicts ht
        omega
  · rw [if_neg hpa, if_pos hs] at hmem; exact hmem

-- Full decomposition of a star path into P-iterations.
-- This is the hardest proof — requires well-founded induction on path length.
-- The key difficulty: loop-back transitions (p.accept →ε→ p.start) stay
-- within P's state range but aren't P-transitions, so simple path projection
-- doesn't work. Must decompose at loop-back and exit points.
private theorem star_decompose {P : RegularExpression α}
    (x : List (Option α))
    (hpath : (star P).toRegexNFA.toεNFA.IsPath
      P.toRegexNFA.start (P.toRegexNFA.bound + 1) x) :
    ∃ L : List (List α), x.reduceOption = L.flatten ∧
      ∀ y ∈ L, y ∈ P.toεNFA.accepts := by
  sorry

-- Helper for the forward theorem (handles dependent elimination)
private theorem star_forward_aux {P : RegularExpression α}
    {s t : ℕ} {x' : List (Option α)}
    (hpath : (star P).toRegexNFA.toεNFA.IsPath s t x')
    (hs : s = P.toRegexNFA.bound)
    (ht : t = P.toRegexNFA.bound + 1) :
    ∃ L : List (List α), x'.reduceOption = L.flatten ∧
      ∀ y ∈ L, y ∈ P.toεNFA.accepts := by
  induction hpath with
  | nil => omega
  | cons t' _ u a x_rest hmem hpath_rest ih =>
    subst hs
    have hmem' : t' ∈ (star P).toRegexNFA.step P.toRegexNFA.bound a := hmem
    dsimp only [toRegexNFA] at hmem'
    by_cases ha : a = none
    · subst ha; rw [if_pos ⟨rfl, rfl⟩] at hmem'
      rcases hmem' with rfl | rfl
      · -- t' = p.start: decompose via star_decompose
        have hpath_rest' : (star P).toRegexNFA.toεNFA.IsPath
            P.toRegexNFA.start (P.toRegexNFA.bound + 1) x_rest := by
          rw [← ht]; exact hpath_rest
        obtain ⟨L, hL_red, hL_mem⟩ := star_decompose x_rest hpath_rest'
        exact ⟨L, by simpa [List.reduceOption] using hL_red, hL_mem⟩
      · -- t' = newAccept: empty string
        obtain ⟨rfl, rfl⟩ := star_path_from_newAccept_aux hpath_rest rfl
        exact ⟨[], by simp [List.reduceOption], fun _ h => nomatch h⟩
    · -- a ≠ none: no non-ε transitions from newStart
      rw [if_neg (by tauto)] at hmem'
      rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)] at hmem'
      rw [if_neg (by omega)] at hmem'
      exact hmem'.elim

-- Forward theorem
theorem star_forward {P : RegularExpression α} {x : List α}
    (hx : x ∈ (star P).toεNFA.accepts) :
    x ∈ P.toεNFA.accepts∗ := by
  rw [εNFA.mem_accepts_iff_exists_path] at hx
  obtain ⟨s₁, s₂, x', hs₁, hs₂, hred, hpath⟩ := hx
  have hs₁_eq : s₁ = P.toRegexNFA.bound := by
    have : s₁ ∈ ({(star P).toRegexNFA.start} : Set ℕ) := hs₁
    rw [star_toRegexNFA_start] at this; exact this
  have hs₂_eq : s₂ = P.toRegexNFA.bound + 1 := by
    have : s₂ ∈ ({(star P).toRegexNFA.accept} : Set ℕ) := hs₂
    rw [star_toRegexNFA_accept] at this; exact this
  subst hs₁_eq; subst hs₂_eq
  rw [Language.mem_kstar]
  obtain ⟨L, hL_red, hL_mem⟩ := star_forward_aux hpath rfl rfl
  exact ⟨L, by rw [← hred, hL_red], hL_mem⟩

theorem toεNFA_star_accepts (P : RegularExpression α) :
    (toεNFA (star P)).accepts = P.toεNFA.accepts∗ := by
  ext x
  constructor
  · exact star_forward
  · exact star_backward

end RegularExpression
