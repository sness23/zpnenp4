/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: sness
-/
import RegexNFA.Basic
import RegexNFA.Plus
import RegexNFA.Comp
import RegexNFA.Star

/-!
# Correctness of Thompson's Construction

We prove that the ε-NFA produced by `RegularExpression.toRegexNFA` accepts exactly
the language of the original regular expression.

## Strategy

We use `εNFA.mem_accepts_iff_exists_path` which characterizes acceptance via paths.
For the base cases, we classify all possible paths in the ε-NFA.
-/

open Set Computability

variable {α : Type*} [DecidableEq α]

namespace RegularExpression

-- Helpers for unfolding the constructions
private theorem unfold_start (P : RegularExpression α) :
    (toεNFA P).start = {P.toRegexNFA.start} := by
  unfold toεNFA RegexNFA.toεNFA; rfl

private theorem unfold_accept (P : RegularExpression α) :
    (toεNFA P).accept = {P.toRegexNFA.accept} := by
  unfold toεNFA RegexNFA.toεNFA; rfl

/-! ### Zero case -/

private theorem zero_step_empty (s : ℕ) (c : Option α) :
    (toεNFA (zero : RegularExpression α)).step s c = ∅ := by
  unfold toεNFA RegexNFA.toεNFA toRegexNFA; rfl

private theorem zero_path_trivial {s t : ℕ} {x : List (Option α)}
    (h : (toεNFA (zero : RegularExpression α)).IsPath s t x) :
    s = t ∧ x = [] := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ hmem _ _ =>
    rw [zero_step_empty] at hmem; simp at hmem

/-- The `zero` regex produces an ε-NFA that accepts nothing. -/
theorem toεNFA_zero_accepts :
    (toεNFA (zero : RegularExpression α)).accepts = (∅ : Set (List α)) := by
  ext x
  constructor
  · rw [εNFA.mem_accepts_iff_exists_path]
    rintro ⟨s₁, s₂, x', hs₁, hs₂, _, hpath⟩
    obtain ⟨rfl, _⟩ := zero_path_trivial hpath
    -- s₁ ∈ start = {0} and s₁ ∈ accept = {1}
    rw [unfold_start] at hs₁
    rw [unfold_accept] at hs₂
    simp [toRegexNFA] at hs₁ hs₂
    omega
  · intro h; exact h.elim

/-! ### Epsilon case -/

private theorem eps_step_eq (s : ℕ) (c : Option α) :
    (toεNFA (epsilon : RegularExpression α)).step s c =
      if s = 0 ∧ c = none then {1} else ∅ := by
  unfold toεNFA RegexNFA.toεNFA toRegexNFA; rfl

private theorem eps_path_cases {s t : ℕ} {x : List (Option α)}
    (h : (toεNFA (epsilon : RegularExpression α)).IsPath s t x) :
    (s = t ∧ x = []) ∨ (s = 0 ∧ t = 1 ∧ x = [none]) := by
  induction h with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons t' s' u a x hmem _hpath ih =>
    rw [eps_step_eq] at hmem
    split at hmem
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      have : t' = 1 := hmem
      subst this
      rcases ih with ⟨rfl, rfl⟩ | ⟨h1, _, _⟩
      · right; exact ⟨rfl, rfl, rfl⟩
      · exfalso; omega
    next => simp at hmem

/-- The `epsilon` regex produces an ε-NFA that accepts exactly {[]}. -/
theorem toεNFA_epsilon_accepts :
    (toεNFA (epsilon : RegularExpression α)).accepts = {[]} := by
  ext x
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s₁, s₂, x', hs₁, hs₂, hred, hpath⟩
    rw [unfold_start] at hs₁
    rw [unfold_accept] at hs₂
    simp [toRegexNFA] at hs₁ hs₂
    subst hs₁; subst hs₂
    rcases eps_path_cases hpath with ⟨h, _⟩ | ⟨_, _, rfl⟩
    · omega
    · simpa [List.reduceOption] using hred
  · intro hx
    have : x = [] := hx
    subst this
    refine ⟨0, 1, [none], ?_, ?_, rfl, ?_⟩
    · rw [unfold_start]; simp [toRegexNFA]
    · rw [unfold_accept]; simp [toRegexNFA]
    · exact εNFA.IsPath.cons 1 0 1 none []
        (by rw [eps_step_eq]; simp) (εNFA.IsPath.nil _)

/-! ### Char case -/

private theorem char_step_eq (a : α) (s : ℕ) (c : Option α) :
    (toεNFA (char a : RegularExpression α)).step s c =
      if s = 0 ∧ c = some a then {1} else ∅ := by
  unfold toεNFA RegexNFA.toεNFA toRegexNFA; rfl

private theorem char_path_cases (a : α) {s t : ℕ} {x : List (Option α)}
    (h : (toεNFA (char a : RegularExpression α)).IsPath s t x) :
    (s = t ∧ x = []) ∨ (s = 0 ∧ t = 1 ∧ x = [some a]) := by
  induction h with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons t' s' u c x hmem _hpath ih =>
    rw [char_step_eq] at hmem
    split at hmem
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      have : t' = 1 := hmem
      subst this
      rcases ih with ⟨rfl, rfl⟩ | ⟨h1, _, _⟩
      · right; exact ⟨rfl, rfl, rfl⟩
      · exfalso; omega
    next => simp at hmem

/-- The `char a` regex produces an ε-NFA that accepts exactly {[a]}. -/
theorem toεNFA_char_accepts (a : α) :
    (toεNFA (char a : RegularExpression α)).accepts = {[a]} := by
  ext x
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s₁, s₂, x', hs₁, hs₂, hred, hpath⟩
    rw [unfold_start] at hs₁
    rw [unfold_accept] at hs₂
    simp [toRegexNFA] at hs₁ hs₂
    subst hs₁; subst hs₂
    rcases char_path_cases a hpath with ⟨h, _⟩ | ⟨_, _, rfl⟩
    · omega
    · simp [List.reduceOption] at hred; exact hred.symm
  · intro hx
    have : x = [a] := hx
    subst this
    refine ⟨0, 1, [some a], ?_, ?_, rfl, ?_⟩
    · rw [unfold_start]; simp [toRegexNFA]
    · rw [unfold_accept]; simp [toRegexNFA]
    · exact εNFA.IsPath.cons 1 0 1 (some a) []
        (by rw [char_step_eq]; simp) (εNFA.IsPath.nil _)

/-! ### Inductive cases (plus, comp, star)

For the inductive cases, the key challenge is relating paths in the composite
ε-NFA (which operates on shifted states) to paths in the sub-automata.

Each case requires:
1. A "path decomposition" lemma: any accepting path in the composite ε-NFA
   can be projected into paths in the sub-automata
2. A "path composition" lemma: paths in the sub-automata can be lifted to
   paths in the composite ε-NFA
-/

-- The inductive case theorems are proved in Plus.lean, Comp.lean, and Star.lean:
-- `toεNFA_plus_accepts` (Plus.lean)
-- `toεNFA_comp_accepts` (Comp.lean)
-- `toεNFA_star_accepts` (Star.lean)

/-! ### Main correctness theorem -/

/-- Thompson's construction is correct: the ε-NFA accepts the regex's language.

The proof proceeds by induction on the regex. The base cases (zero, epsilon, char)
are proved above. The inductive cases follow from the plus/comp/star theorems
together with the induction hypotheses. -/
theorem toεNFA_correct (P : RegularExpression α) :
    P.toεNFA.accepts = P.matches' := by
  induction P with
  | zero => exact toεNFA_zero_accepts
  | epsilon => exact toεNFA_epsilon_accepts
  | char a => exact toεNFA_char_accepts a
  | plus P Q ihP ihQ =>
    have h := toεNFA_plus_accepts P Q
    rw [ihP, ihQ] at h
    exact h
  | comp P Q ihP ihQ =>
    have h := toεNFA_comp_accepts P Q
    rw [ihP, ihQ] at h
    exact h
  | star P ih =>
    have h := toεNFA_star_accepts P
    rw [ih] at h
    exact h

end RegularExpression
