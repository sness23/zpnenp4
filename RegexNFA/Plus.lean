/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: sness
-/
import RegexNFA.Basic

/-!
# Correctness of Thompson's Construction: Plus (Union) Case

We prove that `(P + Q).toεNFA.accepts = P.toεNFA.accepts + Q.toεNFA.accepts`.

The backward direction (P or Q accepts → P+Q accepts) is proved by
path lifting. The forward direction is more involved and uses sorry
for now.
-/

open Set Computability

variable {α : Type*} [DecidableEq α]

namespace RegularExpression

/-! ### Key step function properties -/

-- The plus construction's step, for states in P's range, includes P's step
-- We work directly with .toRegexNFA to avoid match-on-variable issues
theorem plus_step_includes_p {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} (hs : s < P.toRegexNFA.bound) :
    P.toRegexNFA.step s c ⊆ (plus P Q).toRegexNFA.step s c := by
  intro t ht
  unfold toRegexNFA; simp only
  have hns : ¬(s = P.toRegexNFA.bound + Q.toRegexNFA.bound ∧ c = none) := by
    intro ⟨h, _⟩; omega
  rw [if_neg hns]
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa]; left; exact ht
  · rw [if_neg hpa]
    have hnq : ¬(s = P.toRegexNFA.bound + Q.toRegexNFA.accept ∧ c = none) := by
      intro ⟨h, _⟩; have := Q.toRegexNFA.accept_lt; omega
    rw [if_neg hnq, if_pos hs]
    exact ht

-- Path lifting: a path in P's ε-NFA lifts to the plus ε-NFA
-- (since the step function is a superset for states in P's range)
theorem lift_p_path {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : P.toRegexNFA.toεNFA.IsPath s t x)
    (hs : s < P.toRegexNFA.bound) :
    (plus P Q).toRegexNFA.toεNFA.IsPath s t x := by
  induction hpath with
  | nil => exact εNFA.IsPath.nil _
  | cons t' s' u a x hmem _hpath ih =>
    have ht'_lt : t' < P.toRegexNFA.bound :=
      P.toRegexNFA.step_lt s' a t' hmem
    exact εNFA.IsPath.cons t' s' u a x
      (plus_step_includes_p hs hmem) (ih ht'_lt)

-- Unfolding lemmas for the plus construction
@[simp] theorem plus_toRegexNFA_start (P Q : RegularExpression α) :
    (plus P Q).toRegexNFA.start = P.toRegexNFA.bound + Q.toRegexNFA.bound := by
  simp [toRegexNFA]

@[simp] theorem plus_toRegexNFA_accept (P Q : RegularExpression α) :
    (plus P Q).toRegexNFA.accept = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1 := by
  simp [toRegexNFA]

@[simp] theorem plus_toRegexNFA_bound (P Q : RegularExpression α) :
    (plus P Q).toRegexNFA.bound = P.toRegexNFA.bound + Q.toRegexNFA.bound + 2 := by
  simp [toRegexNFA]

-- Step function point lemmas
-- The `plus` step function is defined via nested if-then-else on the state
-- After `dsimp [toRegexNFA]`, the condition `s = newStart ∧ c = none` becomes
-- `s = p.bound + q.bound ∧ c = none` where p/q are `P/Q.toRegexNFA`.
-- We use `Set.mem_insert_iff` and `Set.mem_union` to navigate the result sets.

private theorem plus_step_newStart_to_p (P Q : RegularExpression α) :
    P.toRegexNFA.start ∈
      (plus P Q).toRegexNFA.step
        (P.toRegexNFA.bound + Q.toRegexNFA.bound) none := by
  change P.toRegexNFA.start ∈ (plus P Q).toRegexNFA.step _ _
  dsimp only [toRegexNFA]
  rw [if_pos ⟨rfl, rfl⟩]
  exact Set.mem_insert _ _

private theorem plus_step_newStart_to_q (P Q : RegularExpression α) :
    P.toRegexNFA.bound + Q.toRegexNFA.start ∈
      (plus P Q).toRegexNFA.step
        (P.toRegexNFA.bound + Q.toRegexNFA.bound) none := by
  change _ ∈ (plus P Q).toRegexNFA.step _ _
  dsimp only [toRegexNFA]
  rw [if_pos ⟨rfl, rfl⟩]
  exact Set.mem_insert_of_mem _ rfl

private theorem plus_step_paccept_to_newAccept (P Q : RegularExpression α) :
    (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) ∈
      (plus P Q).toRegexNFA.step P.toRegexNFA.accept none := by
  change _ ∈ (plus P Q).toRegexNFA.step _ _
  dsimp only [toRegexNFA]
  have hns : ¬(P.toRegexNFA.accept =
    P.toRegexNFA.bound + Q.toRegexNFA.bound) := by
    have := P.toRegexNFA.accept_lt; omega
  rw [if_neg (by tauto : ¬(_ = _ ∧ _ = _))]
  rw [if_pos ⟨rfl, rfl⟩]
  exact Set.mem_union_right _ rfl

/-! ### Backward: P accepts → P+Q accepts -/

theorem plus_backward_p {P Q : RegularExpression α} {x : List α}
    (hx : x ∈ P.toεNFA.accepts) :
    x ∈ (plus P Q).toεNFA.accepts := by
  rw [εNFA.mem_accepts_iff_exists_path] at hx ⊢
  obtain ⟨s₁, s₂, x', hs₁, hs₂, hred, hpath⟩ := hx
  -- s₁ = p.start, s₂ = p.accept
  have hs₁_eq : s₁ = P.toRegexNFA.start := hs₁
  have hs₂_eq : s₂ = P.toRegexNFA.accept := hs₂
  subst hs₁_eq; subst hs₂_eq
  -- Lift path
  have hlifted := lift_p_path (Q := Q) hpath P.toRegexNFA.start_lt
  -- Full path: newStart →ε→ p.start →[lifted]→ p.accept →ε→ newAccept
  refine ⟨P.toRegexNFA.bound + Q.toRegexNFA.bound,
         P.toRegexNFA.bound + Q.toRegexNFA.bound + 1,
         none :: x' ++ [none], ?_, ?_, ?_, ?_⟩
  · -- start membership
    show _ ∈ {(plus P Q).toRegexNFA.start}
    rw [plus_toRegexNFA_start]; rfl
  · -- accept membership
    show _ ∈ {(plus P Q).toRegexNFA.accept}
    rw [plus_toRegexNFA_accept]; rfl
  · -- reduceOption
    simp [List.reduceOption, List.filterMap_append]; exact hred
  · -- Path: newStart →[none]→ p.start →[x']→ p.accept →[none]→ newAccept
    show (plus P Q).toRegexNFA.toεNFA.IsPath _ _ _
    have h1 : (plus P Q).toRegexNFA.toεNFA.IsPath
      P.toRegexNFA.start (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1)
      (x' ++ [none]) := by
      rw [εNFA.isPath_append]
      exact ⟨P.toRegexNFA.accept, hlifted,
        εNFA.IsPath.cons _ _ _ none []
          (plus_step_paccept_to_newAccept P Q) (εNFA.IsPath.nil _)⟩
    exact εNFA.IsPath.cons _ _ _ none _
      (plus_step_newStart_to_p P Q) h1

/-! ### Q-side lemmas (symmetric to P with state offset) -/

-- Q's step (shifted) is included in plus step for Q-range states
theorem plus_step_includes_q {P Q : RegularExpression α}
    {s : ℕ} {c : Option α}
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound) :
    (Q.toRegexNFA.step (s - P.toRegexNFA.bound) c).image (· + P.toRegexNFA.bound) ⊆
      (plus P Q).toRegexNFA.step s c := by
  intro t ht
  change t ∈ (plus P Q).toRegexNFA.step s c
  dsimp only [toRegexNFA]
  -- s is in Q's range, so s ≠ newStart (newStart = p.bound + q.bound ≥ s is possible
  -- only if s = p.bound + q.bound, but s < p.bound + q.bound)
  have hns : ¬(s = P.toRegexNFA.bound + Q.toRegexNFA.bound ∧ c = none) := by
    intro ⟨h, _⟩; omega
  rw [if_neg hns]
  -- s ≠ p.accept (since s ≥ p.bound > p.accept)
  have hnpa : ¬(s = P.toRegexNFA.accept ∧ c = none) := by
    intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega
  rw [if_neg hnpa]
  by_cases hqa : s = P.toRegexNFA.bound + Q.toRegexNFA.accept ∧ c = none
  · rw [if_pos hqa]
    -- The step includes Q's shifted step in the middle union
    exact Set.mem_union_left _ (Set.mem_union_right _
      (by rw [if_pos ⟨hs1, hs2⟩]; exact ht))
  · rw [if_neg hqa]
    -- s not < p.bound
    rw [if_neg (by omega)]
    rw [if_pos ⟨hs1, hs2⟩]
    exact ht

-- Lift a Q-path (with offset) to the plus automaton
theorem lift_q_path {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : Q.toRegexNFA.toεNFA.IsPath s t x)
    (hs : s < Q.toRegexNFA.bound) :
    (plus P Q).toRegexNFA.toεNFA.IsPath
      (s + P.toRegexNFA.bound) (t + P.toRegexNFA.bound) x := by
  induction hpath with
  | nil => exact εNFA.IsPath.nil _
  | cons t' s' u a x hmem _hpath ih =>
    have ht'_lt : t' < Q.toRegexNFA.bound :=
      Q.toRegexNFA.step_lt s' a t' hmem
    have hs'_bound : P.toRegexNFA.bound ≤ s' + P.toRegexNFA.bound := by omega
    have hs'_bound2 : s' + P.toRegexNFA.bound <
        P.toRegexNFA.bound + Q.toRegexNFA.bound := by omega
    -- t' ∈ Q.step s' a, so (t' + qOff) ∈ (Q.step s' a).image (· + qOff)
    have hmem_shifted : t' + P.toRegexNFA.bound ∈
        (Q.toRegexNFA.step s' a).image (· + P.toRegexNFA.bound) :=
      Set.mem_image_of_mem _ hmem
    -- Use Nat.add_sub_cancel to show (s' + qOff) - qOff = s'
    have hsub : s' + P.toRegexNFA.bound - P.toRegexNFA.bound = s' := by omega
    have hmem_plus : t' + P.toRegexNFA.bound ∈
        (plus P Q).toRegexNFA.step (s' + P.toRegexNFA.bound) a := by
      have h := plus_step_includes_q (P := P) (Q := Q) (c := a) hs'_bound hs'_bound2
      rw [hsub] at h
      exact h hmem_shifted
    exact εNFA.IsPath.cons _ _ _ a x hmem_plus (ih ht'_lt)

-- Step from qOff + q.accept to newAccept
private theorem plus_step_qaccept_to_newAccept (P Q : RegularExpression α) :
    (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) ∈
      (plus P Q).toRegexNFA.step
        (P.toRegexNFA.bound + Q.toRegexNFA.accept) none := by
  change _ ∈ (plus P Q).toRegexNFA.step _ _
  dsimp only [toRegexNFA]
  -- not newStart
  have hns : ¬(P.toRegexNFA.bound + Q.toRegexNFA.accept =
    P.toRegexNFA.bound + Q.toRegexNFA.bound ∧ (none : Option α) = none) := by
    intro ⟨h, _⟩; have := Q.toRegexNFA.accept_lt; omega
  rw [if_neg hns]
  -- not p.accept
  have hnpa : ¬(P.toRegexNFA.bound + Q.toRegexNFA.accept =
    P.toRegexNFA.accept ∧ (none : Option α) = none) := by
    intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega
  rw [if_neg hnpa]
  -- IS qOff + q.accept
  rw [if_pos ⟨rfl, rfl⟩]
  -- newAccept is in the rightmost singleton
  exact Set.mem_union_right _ rfl

-- Backward: Q accepts → P+Q accepts
theorem plus_backward_q {P Q : RegularExpression α} {x : List α}
    (hx : x ∈ Q.toεNFA.accepts) :
    x ∈ (plus P Q).toεNFA.accepts := by
  rw [εNFA.mem_accepts_iff_exists_path] at hx ⊢
  obtain ⟨s₁, s₂, x', hs₁, hs₂, hred, hpath⟩ := hx
  have hs₁_eq : s₁ = Q.toRegexNFA.start := hs₁
  have hs₂_eq : s₂ = Q.toRegexNFA.accept := hs₂
  subst hs₁_eq; subst hs₂_eq
  -- Lift path with offset
  have hlifted := lift_q_path (P := P) hpath Q.toRegexNFA.start_lt
  -- Full path: newStart →ε→ qOff+q.start →[lifted]→ qOff+q.accept →ε→ newAccept
  refine ⟨P.toRegexNFA.bound + Q.toRegexNFA.bound,
         P.toRegexNFA.bound + Q.toRegexNFA.bound + 1,
         none :: x' ++ [none], ?_, ?_, ?_, ?_⟩
  · show _ ∈ {(plus P Q).toRegexNFA.start}
    rw [plus_toRegexNFA_start]; rfl
  · show _ ∈ {(plus P Q).toRegexNFA.accept}
    rw [plus_toRegexNFA_accept]; rfl
  · simp [List.reduceOption, List.filterMap_append]; exact hred
  · show (plus P Q).toRegexNFA.toεNFA.IsPath _ _ _
    have h1 : (plus P Q).toRegexNFA.toεNFA.IsPath
      (Q.toRegexNFA.start + P.toRegexNFA.bound)
      (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1)
      (x' ++ [none]) := by
      rw [εNFA.isPath_append]
      refine ⟨Q.toRegexNFA.accept + P.toRegexNFA.bound, hlifted, ?_⟩
      -- qOff + q.accept →ε→ newAccept
      have : Q.toRegexNFA.accept + P.toRegexNFA.bound =
        P.toRegexNFA.bound + Q.toRegexNFA.accept := by omega
      rw [this]
      exact εNFA.IsPath.cons _ _ _ none []
        (plus_step_qaccept_to_newAccept P Q) (εNFA.IsPath.nil _)
    -- Adjust: Q.start + P.bound = P.bound + Q.start
    have hadj : Q.toRegexNFA.start + P.toRegexNFA.bound =
      P.toRegexNFA.bound + Q.toRegexNFA.start := by omega
    rw [hadj] at h1
    exact εNFA.IsPath.cons _ _ _ none _
      (plus_step_newStart_to_q P Q) h1

/-! ### Forward direction helpers -/

-- newAccept is a dead end
private theorem plus_newAccept_dead (P Q : RegularExpression α) (c : Option α) :
    (plus P Q).toRegexNFA.step
      (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) c = ∅ := by
  change (plus P Q).toRegexNFA.step _ c = ∅
  dsimp only [toRegexNFA]
  rw [if_neg (by omega : ¬(_ = _ ∧ _))]
  rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)]
  rw [if_neg (by intro ⟨h, _⟩; have := Q.toRegexNFA.accept_lt; omega)]
  rw [if_neg (by omega)]
  rw [if_neg (by omega)]

-- Path from newAccept is trivial
private theorem plus_path_from_newAccept_aux {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (h : (plus P Q).toRegexNFA.toεNFA.IsPath s t x)
    (hs : s = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) :
    t = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1 ∧ x = [] := by
  induction h with
  | nil => exact ⟨hs, rfl⟩
  | cons t' _ _ a _ hmem _ _ =>
    subst hs
    have hmem' : t' ∈ (plus P Q).toRegexNFA.step _ a := hmem
    rw [plus_newAccept_dead P Q a] at hmem'
    exact hmem'.elim

private theorem plus_path_from_newAccept {P Q : RegularExpression α}
    {t : ℕ} {x : List (Option α)}
    (h : (plus P Q).toRegexNFA.toεNFA.IsPath
      (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) t x) :
    t = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1 ∧ x = [] :=
  plus_path_from_newAccept_aux h rfl

-- For P-range states: if step produces newAccept, then s = p.accept and c = none
-- and the target comes from p.step or is newAccept
private theorem plus_step_in_p {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs : s < P.toRegexNFA.bound)
    (hmem : t ∈ (plus P Q).toRegexNFA.step s c)
    (ht : t < P.toRegexNFA.bound) :
    t ∈ P.toRegexNFA.step s c := by
  change t ∈ (plus P Q).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  rw [if_neg (by intro ⟨h, _⟩; omega)] at hmem
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa] at hmem
    rcases hmem with h | h
    · exact h
    · -- t = newAccept, but t < p.bound, contradiction
      simp at h; omega
  · rw [if_neg hpa] at hmem
    have hnq : ¬(s = P.toRegexNFA.bound + Q.toRegexNFA.accept ∧ c = none) := by
      intro ⟨h, _⟩; have := Q.toRegexNFA.accept_lt; omega
    rw [if_neg hnq, if_pos hs] at hmem; exact hmem

-- For P-range states, the ONLY target ≥ p.bound is newAccept
-- (from p.accept via ε), meaning s = p.accept ∧ c = none
private theorem plus_step_exit_p {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs : s < P.toRegexNFA.bound)
    (hmem : t ∈ (plus P Q).toRegexNFA.step s c)
    (ht : P.toRegexNFA.bound ≤ t) :
    s = P.toRegexNFA.accept ∧ c = none ∧
      t = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1 := by
  change t ∈ (plus P Q).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  rw [if_neg (by intro ⟨h, _⟩; omega)] at hmem
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa] at hmem
    rcases hmem with h | h
    · have := P.toRegexNFA.step_lt _ _ _ h; omega
    · exact ⟨hpa.1, hpa.2, h⟩
  · rw [if_neg hpa] at hmem
    have hnq : ¬(s = P.toRegexNFA.bound + Q.toRegexNFA.accept ∧ c = none) := by
      intro ⟨h, _⟩; have := Q.toRegexNFA.accept_lt; omega
    rw [if_neg hnq, if_pos hs] at hmem
    have := P.toRegexNFA.step_lt _ _ _ hmem; omega

-- Path from P's range to newAccept decomposes as P-path + final ε
-- We generalize the endpoint to make induction work
private theorem plus_project_p_aux {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : (plus P Q).toRegexNFA.toεNFA.IsPath s t x)
    (hs : s < P.toRegexNFA.bound)
    (ht : t = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) :
    ∃ x₁, x = x₁ ++ [none] ∧
      P.toRegexNFA.toεNFA.IsPath s P.toRegexNFA.accept x₁ := by
  induction hpath with
  | nil => omega
  | cons t' s' u a x hmem hpath_rest ih =>
    by_cases ht' : t' < P.toRegexNFA.bound
    · obtain ⟨x₁, hx₁, hp⟩ := ih ht' ht
      exact ⟨a :: x₁, by simp [hx₁],
        εNFA.IsPath.cons _ _ _ _ _ (plus_step_in_p hs hmem ht') hp⟩
    · push_neg at ht'
      obtain ⟨rfl, rfl, rfl⟩ := plus_step_exit_p hs hmem ht'
      obtain ⟨rfl, rfl⟩ := plus_path_from_newAccept hpath_rest
      exact ⟨[], rfl, εNFA.IsPath.nil _⟩

private theorem plus_project_p {P Q : RegularExpression α}
    {s : ℕ} {x : List (Option α)}
    (hpath : (plus P Q).toRegexNFA.toεNFA.IsPath s
      (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) x)
    (hs : s < P.toRegexNFA.bound) :
    ∃ x₁, x = x₁ ++ [none] ∧
      P.toRegexNFA.toεNFA.IsPath s P.toRegexNFA.accept x₁ :=
  plus_project_p_aux hpath hs rfl

-- Symmetric: for Q-range states
private theorem plus_step_in_q_range {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound)
    (hmem : t ∈ (plus P Q).toRegexNFA.step s c)
    (ht1 : P.toRegexNFA.bound ≤ t)
    (ht2 : t < P.toRegexNFA.bound + Q.toRegexNFA.bound) :
    t ∈ (Q.toRegexNFA.step (s - P.toRegexNFA.bound) c).image
        (· + P.toRegexNFA.bound) := by
  change t ∈ (plus P Q).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  rw [if_neg (by intro ⟨h, _⟩; omega)] at hmem
  rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)] at hmem
  by_cases hqa : s = P.toRegexNFA.bound + Q.toRegexNFA.accept ∧ c = none
  · rw [if_pos hqa] at hmem
    rcases hmem with (hmem | hmem) | hmem
    · rw [if_neg (by omega)] at hmem; exact hmem.elim
    · rw [if_pos ⟨hs1, hs2⟩] at hmem; exact hmem
    · simp at hmem; omega
  · rw [if_neg hqa] at hmem
    rw [if_neg (by omega), if_pos ⟨hs1, hs2⟩] at hmem
    exact hmem

private theorem plus_step_exit_q {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound)
    (hmem : t ∈ (plus P Q).toRegexNFA.step s c)
    (ht : ¬(P.toRegexNFA.bound ≤ t ∧
      t < P.toRegexNFA.bound + Q.toRegexNFA.bound)) :
    s = P.toRegexNFA.bound + Q.toRegexNFA.accept ∧ c = none ∧
      t = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1 := by
  change t ∈ (plus P Q).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  rw [if_neg (by intro ⟨h, _⟩; omega)] at hmem
  rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)] at hmem
  by_cases hqa : s = P.toRegexNFA.bound + Q.toRegexNFA.accept ∧ c = none
  · rw [if_pos hqa] at hmem
    rcases hmem with (hmem | hmem) | hmem
    · rw [if_neg (by omega)] at hmem; exact hmem.elim
    · rw [if_pos ⟨hs1, hs2⟩] at hmem
      obtain ⟨u, hu, rfl⟩ := hmem
      have hu_lt := Q.toRegexNFA.step_lt _ _ _ hu
      have : u < Q.toRegexNFA.bound := hu_lt
      exfalso; apply ht
      constructor
      · show P.toRegexNFA.bound ≤ u + P.toRegexNFA.bound; omega
      · sorry -- u + p.bound < p.bound + q.bound from u < q.bound
    · exact ⟨hqa.1, hqa.2, hmem⟩
  · rw [if_neg hqa, if_neg (by omega), if_pos ⟨hs1, hs2⟩] at hmem
    obtain ⟨u, hu, rfl⟩ := hmem
    have hu_lt := Q.toRegexNFA.step_lt _ _ _ hu
    have : u < Q.toRegexNFA.bound := hu_lt
    exfalso; apply ht
    constructor
    · show P.toRegexNFA.bound ≤ u + P.toRegexNFA.bound; omega
    · sorry -- u + p.bound < p.bound + q.bound from u < q.bound

private theorem plus_project_q_aux {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : (plus P Q).toRegexNFA.toεNFA.IsPath s t x)
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound)
    (ht : t = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) :
    ∃ x₁, x = x₁ ++ [none] ∧
      Q.toRegexNFA.toεNFA.IsPath
        (s - P.toRegexNFA.bound) Q.toRegexNFA.accept x₁ := by
  induction hpath with
  | nil => omega
  | cons t' s' u a x hmem hpath_rest ih =>
    by_cases ht' : P.toRegexNFA.bound ≤ t' ∧
        t' < P.toRegexNFA.bound + Q.toRegexNFA.bound
    · obtain ⟨x₁, hx₁, hq⟩ := ih ht'.1 ht'.2 ht
      have hmem_q := plus_step_in_q_range hs1 hs2 hmem ht'.1 ht'.2
      obtain ⟨u_q, hu_q, rfl⟩ := hmem_q
      have hsub : u_q + P.toRegexNFA.bound - P.toRegexNFA.bound = u_q := by omega
      rw [hsub] at hq
      exact ⟨a :: x₁, by simp [hx₁],
        εNFA.IsPath.cons u_q _ _ _ _ hu_q hq⟩
    · obtain ⟨rfl, rfl, rfl⟩ := plus_step_exit_q hs1 hs2 hmem ht'
      obtain ⟨rfl, rfl⟩ := plus_path_from_newAccept hpath_rest
      have hsub : P.toRegexNFA.bound + Q.toRegexNFA.accept -
          P.toRegexNFA.bound = Q.toRegexNFA.accept := by omega
      exact ⟨[], rfl, by rw [hsub]; exact εNFA.IsPath.nil _⟩

private theorem plus_project_q {P Q : RegularExpression α}
    {s : ℕ} {x : List (Option α)}
    (hpath : (plus P Q).toRegexNFA.toεNFA.IsPath s
      (P.toRegexNFA.bound + Q.toRegexNFA.bound + 1) x)
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound) :
    ∃ x₁, x = x₁ ++ [none] ∧
      Q.toRegexNFA.toεNFA.IsPath
        (s - P.toRegexNFA.bound) Q.toRegexNFA.accept x₁ :=
  plus_project_q_aux hpath hs1 hs2 rfl

/-! ### The full plus theorem -/

theorem toεNFA_plus_accepts (P Q : RegularExpression α) :
    (toεNFA (P + Q)).accepts =
      P.toεNFA.accepts + Q.toεNFA.accepts := by
  ext x
  constructor
  · -- Forward: (P+Q) accepts → P or Q accepts
    intro hx
    rw [εNFA.mem_accepts_iff_exists_path] at hx
    obtain ⟨s₁, s₂, x', hs₁, hs₂, hred, hpath⟩ := hx
    have hs₁_eq : s₁ = P.toRegexNFA.bound + Q.toRegexNFA.bound := by
      have : s₁ ∈ ({(plus P Q).toRegexNFA.start} : Set ℕ) := hs₁
      rw [plus_toRegexNFA_start] at this; exact this
    have hs₂_eq : s₂ = P.toRegexNFA.bound + Q.toRegexNFA.bound + 1 := by
      have : s₂ ∈ ({(plus P Q).toRegexNFA.accept} : Set ℕ) := hs₂
      rw [plus_toRegexNFA_accept] at this; exact this
    subst hs₁_eq; subst hs₂_eq
    -- First step must be ε from newStart. Use generalize to make induction work.
    generalize hns : P.toRegexNFA.bound + Q.toRegexNFA.bound = ns at hpath
    generalize hna : ns + 1 = na at hpath
    cases hpath with
    | nil => omega
    | cons t' _ _ a x_rest hmem hpath_rest =>
      subst hns; subst hna
      -- t' ∈ {p.start, qOff + q.start}
      have hmem' : t' ∈ (plus P Q).toRegexNFA.step
          (P.toRegexNFA.bound + Q.toRegexNFA.bound) a := hmem
      dsimp only [toRegexNFA] at hmem'
      by_cases ha : a = none
      · -- a = none: first if-branch taken
        subst ha; rw [if_pos ⟨rfl, rfl⟩] at hmem'
        rcases hmem' with rfl | rfl
        · -- t' = p.start: P branch
          left
          obtain ⟨x₁, hx₁, hp_path⟩ :=
            plus_project_p hpath_rest P.toRegexNFA.start_lt
          rw [εNFA.mem_accepts_iff_exists_path]
          refine ⟨P.toRegexNFA.start, P.toRegexNFA.accept, x₁,
            rfl, rfl, ?_, hp_path⟩
          rw [hx₁] at hred
          simp only [List.reduceOption, List.filterMap_append] at hred
          simpa [List.reduceOption] using hred
        · -- t' = qOff + q.start: Q branch
          right
          have hqs_ge : P.toRegexNFA.bound ≤
              P.toRegexNFA.bound + Q.toRegexNFA.start := by omega
          have hqs_lt : P.toRegexNFA.bound + Q.toRegexNFA.start <
              P.toRegexNFA.bound + Q.toRegexNFA.bound := by
            have := Q.toRegexNFA.start_lt; omega
          obtain ⟨x₁, hx₁, hq_path⟩ :=
            plus_project_q hpath_rest hqs_ge hqs_lt
          have hsub : P.toRegexNFA.bound + Q.toRegexNFA.start -
              P.toRegexNFA.bound = Q.toRegexNFA.start := by omega
          rw [hsub] at hq_path
          rw [εNFA.mem_accepts_iff_exists_path]
          refine ⟨Q.toRegexNFA.start, Q.toRegexNFA.accept, x₁,
            rfl, rfl, ?_, hq_path⟩
          rw [hx₁] at hred
          simp only [List.reduceOption, List.filterMap_append] at hred
          simpa [List.reduceOption] using hred
      · -- a ≠ none: all branches give ∅
        rw [if_neg (by tauto)] at hmem'
        rw [if_neg (by intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega)] at hmem'
        rw [if_neg (by intro ⟨h, _⟩; have := Q.toRegexNFA.accept_lt; omega)] at hmem'
        rw [if_neg (by omega)] at hmem'
        rw [if_neg (by omega)] at hmem'
        exact hmem'.elim
  · -- Backward: P or Q accepts → (P+Q) accepts
    intro hx
    rcases hx with hx | hx
    · exact plus_backward_p hx
    · exact plus_backward_q hx

end RegularExpression
