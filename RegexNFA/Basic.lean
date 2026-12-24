/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: sness
-/
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.RegularExpressions

/-!
# Thompson's Construction: Regular Expressions to ε-NFA

This file constructs an ε-NFA from a regular expression using Thompson's construction.

## Main definitions

* `RegexNFA`: a record bundling an ε-NFA over `ℕ` states with its start/accept state
* `RegularExpression.toRegexNFA`: Thompson's construction
* `RegularExpression.toεNFA`: the resulting ε-NFA

## References

* Ken Thompson, "Programming Techniques: Regular expression search algorithm", 1968
-/

open Set Computability

variable {α : Type*}

/-- A fragment of Thompson's construction: an ε-NFA over `ℕ` states with
a designated start state and accept state, plus a bound on the states used. -/
structure RegexNFA (α : Type*) where
  step : ℕ → Option α → Set ℕ
  start : ℕ
  accept : ℕ
  bound : ℕ
  start_lt : start < bound
  accept_lt : accept < bound
  step_lt : ∀ s c t, t ∈ step s c → t < bound

namespace RegexNFA

def toεNFA (M : RegexNFA α) : εNFA α ℕ where
  step := M.step
  start := {M.start}
  accept := {M.accept}

end RegexNFA

namespace RegularExpression

/-- Helper: membership in `if P then S else ∅` implies membership in `S`. -/
private theorem mem_of_mem_ite {P : Prop} [Decidable P] {S : Set ℕ} {t : ℕ}
    (h : t ∈ (if P then S else ∅)) : t ∈ S := by
  split at h
  · exact h
  · exact h.elim

/-- Helper: for `Set.image` membership. -/
private theorem lt_of_mem_image_add {S : Set ℕ} {off bound : ℕ} {t : ℕ}
    (hS : ∀ u, u ∈ S → u < bound) (h : t ∈ S.image (· + off)) : t < bound + off := by
  obtain ⟨u, hu, rfl⟩ := h
  have h1 := hS u hu
  exact Nat.add_lt_add_right h1 off

/-- Thompson's construction. -/
def toRegexNFA [DecidableEq α] : RegularExpression α → RegexNFA α
  | zero => {
      step := fun _ _ => ∅
      start := 0
      accept := 1
      bound := 2
      start_lt := by omega
      accept_lt := by omega
      step_lt := fun _ _ _ h => h.elim
    }
  | epsilon => {
      step := fun s c => if s = 0 ∧ c = none then {1} else ∅
      start := 0
      accept := 1
      bound := 2
      start_lt := by omega
      accept_lt := by omega
      step_lt := fun _ _ _ h => by
        have := mem_of_mem_ite h; simp at this; omega
    }
  | char a => {
      step := fun s c => if s = 0 ∧ c = some a then {1} else ∅
      start := 0
      accept := 1
      bound := 2
      start_lt := by omega
      accept_lt := by omega
      step_lt := fun _ _ _ h => by
        have := mem_of_mem_ite h; simp at this; omega
    }
  | plus P Q =>
    let p := P.toRegexNFA
    let q := Q.toRegexNFA
    let qOff := p.bound
    let newStart := p.bound + q.bound
    let newAccept := p.bound + q.bound + 1
    {
      step := fun s c =>
        if s = newStart ∧ c = none then {p.start, qOff + q.start}
        else if s = p.accept ∧ c = none then (p.step s c) ∪ {newAccept}
        else if s = qOff + q.accept ∧ c = none then
          (if s < p.bound then p.step s c else ∅) ∪
          (if p.bound ≤ s ∧ s < p.bound + q.bound
           then q.step (s - qOff) c |>.image (· + qOff)
           else ∅) ∪
          {newAccept}
        else if s < p.bound then p.step s c
        else if p.bound ≤ s ∧ s < p.bound + q.bound then
          q.step (s - qOff) c |>.image (· + qOff)
        else ∅
      start := newStart
      accept := newAccept
      bound := p.bound + q.bound + 2
      start_lt := by omega
      accept_lt := by omega
      step_lt := by
        intro s c t ht
        -- Peel off the outermost if
        by_cases h1 : s = newStart ∧ c = none
        · rw [if_pos h1] at ht
          simp at ht; rcases ht with rfl | rfl
          · have := p.start_lt; omega
          · have := q.start_lt; omega
        · rw [if_neg h1] at ht
          by_cases h2 : s = p.accept ∧ c = none
          · rw [if_pos h2] at ht
            rcases ht with ht | ht
            · have := p.step_lt _ _ _ ht; omega
            · simp at ht; omega
          · rw [if_neg h2] at ht
            by_cases h3 : s = qOff + q.accept ∧ c = none
            · rw [if_pos h3] at ht
              rcases ht with (ht | ht) | ht
              · have := mem_of_mem_ite ht
                have := p.step_lt _ _ _ this; omega
              · have h' := mem_of_mem_ite ht
                obtain ⟨u, hu, rfl⟩ := h'
                have := q.step_lt _ _ _ hu
                show u + p.bound < p.bound + q.bound + 2; omega
              · simp at ht; show t < p.bound + q.bound + 2; omega
            · rw [if_neg h3] at ht
              by_cases h4 : s < p.bound
              · rw [if_pos h4] at ht
                have := p.step_lt _ _ _ ht
                show t < p.bound + q.bound + 2; omega
              · rw [if_neg h4] at ht
                by_cases h5 : p.bound ≤ s ∧ s < p.bound + q.bound
                · rw [if_pos h5] at ht
                  obtain ⟨u, hu, rfl⟩ := ht
                  have := q.step_lt _ _ _ hu
                  show u + p.bound < p.bound + q.bound + 2; omega
                · rw [if_neg h5] at ht; exact ht.elim
    }
  | comp P Q =>
    let p := P.toRegexNFA
    let q := Q.toRegexNFA
    let qOff := p.bound
    {
      step := fun s c =>
        if s = p.accept ∧ c = none then (p.step s c) ∪ {qOff + q.start}
        else if s < p.bound then p.step s c
        else if p.bound ≤ s ∧ s < p.bound + q.bound then
          q.step (s - qOff) c |>.image (· + qOff)
        else ∅
      start := p.start
      accept := qOff + q.accept
      bound := p.bound + q.bound
      start_lt := by have := p.start_lt; omega
      accept_lt := by have := q.accept_lt; omega
      step_lt := by
        intro s c t ht
        by_cases h1 : s = p.accept ∧ c = none
        · rw [if_pos h1] at ht
          rcases ht with ht | ht
          · have := p.step_lt _ _ _ ht
            show t < p.bound + q.bound; omega
          · simp at ht; have := q.start_lt
            show t < p.bound + q.bound; omega
        · rw [if_neg h1] at ht
          by_cases h2 : s < p.bound
          · rw [if_pos h2] at ht
            have := p.step_lt _ _ _ ht
            show t < p.bound + q.bound; omega
          · rw [if_neg h2] at ht
            by_cases h3 : p.bound ≤ s ∧ s < p.bound + q.bound
            · rw [if_pos h3] at ht
              obtain ⟨u, hu, rfl⟩ := ht
              have := q.step_lt _ _ _ hu
              show u + p.bound < p.bound + q.bound; omega
            · rw [if_neg h3] at ht; exact ht.elim
    }
  | star P =>
    let p := P.toRegexNFA
    let newStart := p.bound
    let newAccept := p.bound + 1
    {
      step := fun s c =>
        if s = newStart ∧ c = none then {p.start, newAccept}
        else if s = p.accept ∧ c = none then
          (p.step s c) ∪ {p.start, newAccept}
        else if s < p.bound then p.step s c
        else ∅
      start := newStart
      accept := newAccept
      bound := p.bound + 2
      start_lt := by omega
      accept_lt := by omega
      step_lt := by
        intro s c t ht
        by_cases h1 : s = newStart ∧ c = none
        · rw [if_pos h1] at ht
          simp at ht; rcases ht with rfl | rfl
          · have := p.start_lt; omega
          · omega
        · rw [if_neg h1] at ht
          by_cases h2 : s = p.accept ∧ c = none
          · rw [if_pos h2] at ht
            rcases ht with ht | ht
            · have := p.step_lt _ _ _ ht; omega
            · simp at ht; rcases ht with rfl | rfl
              · have := p.start_lt; omega
              · omega
          · rw [if_neg h2] at ht
            by_cases h3 : s < p.bound
            · rw [if_pos h3] at ht
              have := p.step_lt _ _ _ ht; omega
            · rw [if_neg h3] at ht; exact ht.elim
    }

/-- The ε-NFA produced by Thompson's construction from a regular expression. -/
def toεNFA [DecidableEq α] (P : RegularExpression α) : εNFA α ℕ :=
  P.toRegexNFA.toεNFA

end RegularExpression
