/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: sness
-/
import RegexNFA.Basic

/-!
# Correctness of Thompson's Construction: Comp (Concatenation) Case

We prove that `(P * Q).toεNFA.accepts = P.toεNFA.accepts * Q.toεNFA.accepts`.
-/

open Set Computability

variable {α : Type*} [DecidableEq α]

namespace RegularExpression

/-! ### Unfolding lemmas -/

@[simp] theorem comp_toRegexNFA_start (P Q : RegularExpression α) :
    (comp P Q).toRegexNFA.start = P.toRegexNFA.start := by
  simp [toRegexNFA]

@[simp] theorem comp_toRegexNFA_accept (P Q : RegularExpression α) :
    (comp P Q).toRegexNFA.accept =
      P.toRegexNFA.bound + Q.toRegexNFA.accept := by
  simp [toRegexNFA]

@[simp] theorem comp_toRegexNFA_bound (P Q : RegularExpression α) :
    (comp P Q).toRegexNFA.bound =
      P.toRegexNFA.bound + Q.toRegexNFA.bound := by
  simp [toRegexNFA]

/-! ### Step inclusion for P's range -/

theorem comp_step_includes_p {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} (hs : s < P.toRegexNFA.bound) :
    P.toRegexNFA.step s c ⊆ (comp P Q).toRegexNFA.step s c := by
  intro t ht
  change t ∈ (comp P Q).toRegexNFA.step s c
  dsimp only [toRegexNFA]
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa]; left; exact ht
  · rw [if_neg hpa, if_pos hs]; exact ht

-- P-path lifting
theorem lift_p_path_comp {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : P.toRegexNFA.toεNFA.IsPath s t x)
    (hs : s < P.toRegexNFA.bound) :
    (comp P Q).toRegexNFA.toεNFA.IsPath s t x := by
  induction hpath with
  | nil => exact εNFA.IsPath.nil _
  | cons t' s' u a x hmem _hpath ih =>
    have ht'_lt : t' < P.toRegexNFA.bound :=
      P.toRegexNFA.step_lt s' a t' hmem
    exact εNFA.IsPath.cons t' s' u a x
      (comp_step_includes_p hs hmem) (ih ht'_lt)

/-! ### Step inclusion for Q's range (with offset) -/

theorem comp_step_includes_q {P Q : RegularExpression α}
    {s : ℕ} {c : Option α}
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound) :
    (Q.toRegexNFA.step (s - P.toRegexNFA.bound) c).image (· + P.toRegexNFA.bound) ⊆
      (comp P Q).toRegexNFA.step s c := by
  intro t ht
  change t ∈ (comp P Q).toRegexNFA.step s c
  dsimp only [toRegexNFA]
  -- s ≥ p.bound > p.accept
  have hnpa : ¬(s = P.toRegexNFA.accept ∧ c = none) := by
    intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega
  rw [if_neg hnpa]
  -- s not < p.bound
  rw [if_neg (by omega)]
  rw [if_pos ⟨hs1, hs2⟩]
  exact ht

-- Q-path lifting with offset
theorem lift_q_path_comp {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : Q.toRegexNFA.toεNFA.IsPath s t x)
    (hs : s < Q.toRegexNFA.bound) :
    (comp P Q).toRegexNFA.toεNFA.IsPath
      (s + P.toRegexNFA.bound) (t + P.toRegexNFA.bound) x := by
  induction hpath with
  | nil => exact εNFA.IsPath.nil _
  | cons t' s' u a x hmem _hpath ih =>
    have ht'_lt : t' < Q.toRegexNFA.bound :=
      Q.toRegexNFA.step_lt s' a t' hmem
    have hs'_bound : P.toRegexNFA.bound ≤ s' + P.toRegexNFA.bound := by omega
    have hs'_bound2 : s' + P.toRegexNFA.bound <
        P.toRegexNFA.bound + Q.toRegexNFA.bound := by omega
    have hmem_shifted : t' + P.toRegexNFA.bound ∈
        (Q.toRegexNFA.step s' a).image (· + P.toRegexNFA.bound) :=
      Set.mem_image_of_mem _ hmem
    have hsub : s' + P.toRegexNFA.bound - P.toRegexNFA.bound = s' := by omega
    have hmem_comp : t' + P.toRegexNFA.bound ∈
        (comp P Q).toRegexNFA.step (s' + P.toRegexNFA.bound) a := by
      have h := comp_step_includes_q (P := P) (Q := Q) (c := a) hs'_bound hs'_bound2
      rw [hsub] at h
      exact h hmem_shifted
    exact εNFA.IsPath.cons _ _ _ a x hmem_comp (ih ht'_lt)

/-! ### Junction step: p.accept →ε→ qOff + q.start -/

private theorem comp_step_paccept_to_qstart (P Q : RegularExpression α) :
    (P.toRegexNFA.bound + Q.toRegexNFA.start) ∈
      (comp P Q).toRegexNFA.step P.toRegexNFA.accept none := by
  change _ ∈ (comp P Q).toRegexNFA.step _ _
  dsimp only [toRegexNFA]
  rw [if_pos ⟨rfl, rfl⟩]
  exact Set.mem_union_right _ rfl

/-! ### Backward: P*Q language → comp accepts -/

theorem comp_backward {P Q : RegularExpression α} {x : List α}
    (hx : x ∈ P.toεNFA.accepts * Q.toεNFA.accepts) :
    x ∈ (comp P Q).toεNFA.accepts := by
  -- Decompose x = a ++ b
  rw [Language.mem_mul] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  -- Get P-path for a
  rw [εNFA.mem_accepts_iff_exists_path] at ha
  obtain ⟨s₁, s₂, xp, hs₁, hs₂, hredp, hpathp⟩ := ha
  have hs₁_eq : s₁ = P.toRegexNFA.start := hs₁
  have hs₂_eq : s₂ = P.toRegexNFA.accept := hs₂
  subst hs₁_eq; subst hs₂_eq
  -- Get Q-path for b
  rw [εNFA.mem_accepts_iff_exists_path] at hb
  obtain ⟨t₁, t₂, xq, ht₁, ht₂, hredq, hpathq⟩ := hb
  have ht₁_eq : t₁ = Q.toRegexNFA.start := ht₁
  have ht₂_eq : t₂ = Q.toRegexNFA.accept := ht₂
  subst ht₁_eq; subst ht₂_eq
  -- Lift paths
  have hliftedp := lift_p_path_comp (Q := Q) hpathp P.toRegexNFA.start_lt
  have hliftedq := lift_q_path_comp (P := P) hpathq Q.toRegexNFA.start_lt
  -- Build combined path: p.start →[xp]→ p.accept →[none]→ qOff+q.start →[xq]→ qOff+q.accept
  rw [εNFA.mem_accepts_iff_exists_path]
  refine ⟨P.toRegexNFA.start,
         P.toRegexNFA.bound + Q.toRegexNFA.accept,
         xp ++ [none] ++ xq, ?_, ?_, ?_, ?_⟩
  · show _ ∈ {(comp P Q).toRegexNFA.start}
    rw [comp_toRegexNFA_start]; rfl
  · show _ ∈ {(comp P Q).toRegexNFA.accept}
    rw [comp_toRegexNFA_accept]; rfl
  · -- reduceOption (xp ++ [none] ++ xq) = a ++ b
    have : (xp ++ [none] ++ xq).reduceOption = xp.reduceOption ++ xq.reduceOption := by
      simp [List.reduceOption, List.filterMap_append]
    rw [this, hredp, hredq]
  · -- Build the path
    show (comp P Q).toRegexNFA.toεNFA.IsPath _ _ _
    -- p.start →[xp]→ p.accept →[none]→ qOff+q.start →[xq]→ qOff+q.accept
    have hjunction : (comp P Q).toRegexNFA.toεNFA.IsPath
        P.toRegexNFA.accept
        (Q.toRegexNFA.start + P.toRegexNFA.bound)
        [none] := by
      have hadj : Q.toRegexNFA.start + P.toRegexNFA.bound =
        P.toRegexNFA.bound + Q.toRegexNFA.start := by omega
      rw [hadj]
      exact εNFA.IsPath.cons _ _ _ none []
        (comp_step_paccept_to_qstart P Q) (εNFA.IsPath.nil _)
    have hfull : (comp P Q).toRegexNFA.toεNFA.IsPath
        P.toRegexNFA.start
        (Q.toRegexNFA.accept + P.toRegexNFA.bound)
        (xp ++ [none] ++ xq) := by
      rw [List.append_assoc]
      rw [εNFA.isPath_append]
      exact ⟨P.toRegexNFA.accept, hliftedp,
        by rw [εNFA.isPath_append]; exact ⟨_, hjunction, hliftedq⟩⟩
    have hadj2 : Q.toRegexNFA.accept + P.toRegexNFA.bound =
      P.toRegexNFA.bound + Q.toRegexNFA.accept := by omega
    rw [hadj2] at hfull
    exact hfull

/-! ### Forward: comp accepts → P*Q language -/

-- Key: characterize what comp step produces for P-range states
-- If s < p.bound and t ∈ comp.step s c with t ≥ p.bound,
-- then s = p.accept, c = none, and t = qOff + q.start
private theorem comp_step_exit {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs : s < P.toRegexNFA.bound)
    (hmem : t ∈ (comp P Q).toRegexNFA.step s c)
    (ht : P.toRegexNFA.bound ≤ t) :
    s = P.toRegexNFA.accept ∧ c = none ∧
      t = P.toRegexNFA.bound + Q.toRegexNFA.start := by
  -- Unfold comp step
  change t ∈ (comp P Q).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa] at hmem
    rcases hmem with hmem_p | hmem_q
    · -- t ∈ p.step s c, but then t < p.bound by step_lt
      have := P.toRegexNFA.step_lt _ _ _ hmem_p; omega
    · -- t = qOff + q.start
      exact ⟨hpa.1, hpa.2, hmem_q⟩
  · rw [if_neg hpa, if_pos hs] at hmem
    -- t ∈ p.step s c, so t < p.bound
    have := P.toRegexNFA.step_lt _ _ _ hmem; omega

-- Also: comp step in P's range, staying in P's range → it's a P step
private theorem comp_step_in_p {P Q : RegularExpression α}
    {s : ℕ} {c : Option α} {t : ℕ}
    (hs : s < P.toRegexNFA.bound)
    (hmem : t ∈ (comp P Q).toRegexNFA.step s c)
    (ht : t < P.toRegexNFA.bound) :
    t ∈ P.toRegexNFA.step s c := by
  change t ∈ (comp P Q).toRegexNFA.step s c at hmem
  dsimp only [toRegexNFA] at hmem
  by_cases hpa : s = P.toRegexNFA.accept ∧ c = none
  · rw [if_pos hpa] at hmem
    rcases hmem with hmem_p | hmem_q
    · exact hmem_p
    · -- t = qOff + q.start ≥ p.bound, contradicts ht
      simp at hmem_q; omega
  · rw [if_neg hpa, if_pos hs] at hmem; exact hmem

-- Path junction decomposition: a path from P's range to Q's range
-- must cross via p.accept →ε→ qOff + q.start
private theorem comp_path_junction {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : (comp P Q).toRegexNFA.toεNFA.IsPath s t x)
    (hs : s < P.toRegexNFA.bound)
    (ht : P.toRegexNFA.bound ≤ t) :
    ∃ x₁ x₂, x = x₁ ++ none :: x₂ ∧
      P.toRegexNFA.toεNFA.IsPath s P.toRegexNFA.accept x₁ ∧
      (comp P Q).toRegexNFA.toεNFA.IsPath
        (P.toRegexNFA.bound + Q.toRegexNFA.start) t x₂ := by
  induction hpath with
  | nil =>
    -- s = t, but s < p.bound ≤ t
    omega
  | cons t' s' u a x hmem hpath_rest ih =>
    -- s' →[a]→ t', then t' →[x]→ u
    by_cases ht' : t' < P.toRegexNFA.bound
    · -- t' still in P's range, recurse
      obtain ⟨x₁, x₂, hx, hp_path, hq_path⟩ := ih ht' ht
      refine ⟨a :: x₁, x₂, ?_, ?_, hq_path⟩
      · simp [hx]
      · exact εNFA.IsPath.cons _ _ _ _ _
          (comp_step_in_p hs hmem ht') hp_path
    · -- t' crossed the junction
      push_neg at ht'
      obtain ⟨rfl, rfl, rfl⟩ := comp_step_exit hs hmem ht'
      exact ⟨[], x, rfl, εNFA.IsPath.nil _, hpath_rest⟩

-- For states in Q's shifted range, comp step equals Q's shifted step
private theorem comp_step_in_q {P Q : RegularExpression α}
    {s : ℕ} {c : Option α}
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound) :
    (comp P Q).toRegexNFA.step s c =
      (Q.toRegexNFA.step (s - P.toRegexNFA.bound) c).image
        (· + P.toRegexNFA.bound) := by
  change (comp P Q).toRegexNFA.step s c = _
  dsimp only [toRegexNFA]
  have hna : ¬(s = P.toRegexNFA.accept ∧ c = none) := by
    intro ⟨h, _⟩; have := P.toRegexNFA.accept_lt; omega
  rw [if_neg hna, if_neg (by omega), if_pos ⟨hs1, hs2⟩]

-- Project Q-range path back to Q
-- We state this for arbitrary states in Q's range, using subtraction
private theorem comp_project_q {P Q : RegularExpression α}
    {s t : ℕ} {x : List (Option α)}
    (hpath : (comp P Q).toRegexNFA.toεNFA.IsPath s t x)
    (hs1 : P.toRegexNFA.bound ≤ s)
    (hs2 : s < P.toRegexNFA.bound + Q.toRegexNFA.bound) :
    Q.toRegexNFA.toεNFA.IsPath
      (s - P.toRegexNFA.bound) (t - P.toRegexNFA.bound) x := by
  induction hpath with
  | nil => exact εNFA.IsPath.nil _
  | cons t' s' u a x hmem hpath_rest ih =>
    -- s' is in Q's shifted range
    have hmem' : t' ∈ (comp P Q).toRegexNFA.step s' a := hmem
    rw [comp_step_in_q hs1 hs2] at hmem'
    obtain ⟨u_q, hu_q, rfl⟩ := hmem'
    have hu_q_lt : u_q < Q.toRegexNFA.bound :=
      Q.toRegexNFA.step_lt _ _ _ hu_q
    have ht'_ge : P.toRegexNFA.bound ≤ u_q + P.toRegexNFA.bound := by omega
    have ht'_lt : u_q + P.toRegexNFA.bound <
        P.toRegexNFA.bound + Q.toRegexNFA.bound := by omega
    have hsub : u_q + P.toRegexNFA.bound - P.toRegexNFA.bound = u_q := by omega
    have hih := ih ht'_ge ht'_lt
    rw [hsub] at hih
    exact εNFA.IsPath.cons u_q _ _ a x hu_q hih

theorem toεNFA_comp_accepts (P Q : RegularExpression α) :
    (toεNFA (P * Q)).accepts =
      P.toεNFA.accepts * Q.toεNFA.accepts := by
  ext x
  constructor
  · -- Forward: decompose accepting path at the junction
    intro hx
    rw [εNFA.mem_accepts_iff_exists_path] at hx
    obtain ⟨s₁, s₂, x', hs₁, hs₂, hred, hpath⟩ := hx
    -- s₁ = p.start, s₂ = qOff + q.accept
    have hs₁_eq : s₁ = P.toRegexNFA.start := by
      have : s₁ ∈ ({(comp P Q).toRegexNFA.start} : Set ℕ) := hs₁
      rw [comp_toRegexNFA_start] at this; exact this
    have hs₂_eq : s₂ = P.toRegexNFA.bound + Q.toRegexNFA.accept := by
      have : s₂ ∈ ({(comp P Q).toRegexNFA.accept} : Set ℕ) := hs₂
      rw [comp_toRegexNFA_accept] at this; exact this
    subst hs₁_eq; subst hs₂_eq
    -- Decompose at junction
    have hlt_accept : P.toRegexNFA.bound ≤
        P.toRegexNFA.bound + Q.toRegexNFA.accept := by omega
    obtain ⟨x₁, x₂, hx_eq, hp_path, hq_path⟩ :=
      comp_path_junction hpath P.toRegexNFA.start_lt hlt_accept
    -- Project Q-path
    have hq_start_ge : P.toRegexNFA.bound ≤
        P.toRegexNFA.bound + Q.toRegexNFA.start := by omega
    have hq_start_lt : P.toRegexNFA.bound + Q.toRegexNFA.start <
        P.toRegexNFA.bound + Q.toRegexNFA.bound := by
      have := Q.toRegexNFA.start_lt; omega
    have hq_projected := comp_project_q hq_path hq_start_ge hq_start_lt
    -- Simplify the subtraction
    have hsub1 : P.toRegexNFA.bound + Q.toRegexNFA.start -
        P.toRegexNFA.bound = Q.toRegexNFA.start := by omega
    have hsub2 : P.toRegexNFA.bound + Q.toRegexNFA.accept -
        P.toRegexNFA.bound = Q.toRegexNFA.accept := by omega
    rw [hsub1, hsub2] at hq_projected
    -- Now we have P-path and Q-path. Build the language membership.
    rw [Language.mem_mul]
    refine ⟨x₁.reduceOption, ?_, x₂.reduceOption, ?_, ?_⟩
    · -- x₁.reduceOption ∈ P.toεNFA.accepts
      rw [εNFA.mem_accepts_iff_exists_path]
      exact ⟨P.toRegexNFA.start, P.toRegexNFA.accept, x₁, rfl, rfl, rfl, hp_path⟩
    · -- x₂.reduceOption ∈ Q.toεNFA.accepts
      rw [εNFA.mem_accepts_iff_exists_path]
      exact ⟨Q.toRegexNFA.start, Q.toRegexNFA.accept, x₂, rfl, rfl, rfl, hq_projected⟩
    · -- x₁.reduceOption ++ x₂.reduceOption = x
      rw [hx_eq] at hred
      simp only [List.reduceOption, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, List.nil_append, List.append_assoc] at hred
      exact hred

  · -- Backward
    exact comp_backward

end RegularExpression
