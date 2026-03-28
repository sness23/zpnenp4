# Finite Automata Formalization Across Proof Assistants

## Overview

Finite automata theory is one of the **best-formalized** areas of theoretical
computer science. Unlike complexity theory (where Coq leads by a wide margin),
automata theory has substantial formalizations in multiple systems.

## Coq

### Doczkal, Smolka et al. (Saarland) — The Gold Standard

The most comprehensive formalization, covering ~3000 lines of Coq/Ssreflect:

**Automata models:**
- Deterministic finite automata (DFA)
- Nondeterministic finite automata (NFA)
- NFA with epsilon transitions
- Two-way finite automata (2DFA, 2NFA)

**Key theorems:**
- Myhill-Nerode theorem (constructive version)
- Equivalence of DFA, NFA, regular expressions, and WS1S
- DFA minimization with uniqueness (minimal DFA is unique up to renaming)
- Two-way to one-way automata translation with verified state bounds
- All closure properties (union, intersection, complement, concat, star)
- Decidability of language equivalence for all representations

**Design choices:**
- Uses Ssreflect's `finType` for states — automata are over finite types
- All translations are computable functions, not just existence proofs
- Constructive throughout (no classical axioms for the core theory)

**Code:** https://github.com/palmskog/coq-reglang

### Partial Derivative Automata (Coq)

Separate work formalizing Antimirov's partial derivative construction:
- From regular expressions to NFA via partial derivatives
- Correctness proof of the construction

### RGCoq: Regular Grammars

Formalizes regular grammars and their equivalence with finite automata:
https://github.com/simasgrilo/RGCoq

## Isabelle/HOL

### AFP Automata Entries

- **Regular expressions** — Nipkow's verified lexical analyzer (early work)
- **Myhill-Nerode theorem** — proved using regular expressions
- **Kleene algebra** — Braibant and Pous's tactic

### CAVA Project

Verified automata algorithms for model checking:
- NFA to DFA (powerset construction)
- Epsilon-transition removal
- Hopcroft's DFA minimization
- Büchi automata for LTL model checking

### Hereditarily Finite Sets Approach (Paulson)

An alternative representation using hereditarily finite sets instead of
type-theoretic finite types. Avoids some technical issues with representing
states.

## Lean / Mathlib

### Current State

Lean's formalization of finite automata is **less developed** than Coq or
Isabelle. Mathlib has:

- Basic computability infrastructure
- Some language/grammar theory
- Regular expressions (partial)

But does not yet have:
- Full DFA/NFA formalization with translations
- Myhill-Nerode theorem
- Pumping lemma
- Closure properties

### CSLib Plans

CSLib's roadmap includes models of computation in its first 6-month milestone,
which likely includes finite automata, though the focus appears to be more on
Turing machines and lambda calculus initially.

## Nuprl

Constable's group at Cornell formalized automata theory in Nuprl, including
the **Myhill-Nerode theorem**. This is historically significant as one of the
earliest formalizations of automata theory in a proof assistant.

## Comparison Table

| Feature | Coq | Isabelle | Lean | Nuprl |
|---------|-----|----------|------|-------|
| DFA | ✅ | ✅ | Partial | ✅ |
| NFA | ✅ | ✅ | ❌ | ✅ |
| NFA→DFA (powerset) | ✅ | ✅ (verified) | ❌ | ? |
| DFA minimization | ✅ (unique) | ✅ (Hopcroft) | ❌ | ? |
| Regular expressions | ✅ | ✅ | Partial | ? |
| Myhill-Nerode | ✅ (constructive) | ✅ | ❌ | ✅ |
| Two-way automata | ✅ | ❌ | ❌ | ❌ |
| WS1S | ✅ | ❌ | ❌ | ❌ |
| Pumping lemma | ✅ | ? | ❌ | ? |
| Closure properties | ✅ (all) | ✅ (some) | ❌ | ? |
| Büchi automata | ❌ | ✅ (CAVA) | ❌ | ❌ |

## Sources

- [Regular Language Representations in Coq (JAR 2018)](https://link.springer.com/article/10.1007/s10817-018-9460-x)
- [Two-Way Automata in Coq (Doczkal & Smolka)](https://www.ps.uni-saarland.de/Publications/documents/DoczkalSmolka_2016_Two-Way.pdf)
- [coq-reglang](https://github.com/palmskog/coq-reglang)
- [RGCoq](https://github.com/simasgrilo/RGCoq)
- [Paulson: Automata via HF sets](https://www.cl.cam.ac.uk/~lp15/papers/Formath/automata.pdf)
- [Partial Derivative Automata in Coq](https://link.springer.com/chapter/10.1007/978-3-642-18098-9_7)
