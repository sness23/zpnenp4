# Lean: Complexity Theory Formalization

## Mathlib — Computability Module

### Turing Machines (Mario Carneiro)

Mario Carneiro built the foundational computability infrastructure in Mathlib.
The Turing machine formalization defines a hierarchy of increasingly expressive
machine models:

- **TM0**: Basic Turing machine. A finite function `Γ → Option Γ × stmt` where
  `stmt` is `move d | write a | load f | branch p | goto l | halt`.
- **TM1**: Adds labeled goto statements and function-valued transitions.
- **TM2**: Multi-stack machine — the most expressive model in Mathlib,
  supporting multiple stacks indexed by a type.

The formalization uses a "supports" predicate: a machine M starts in a set S
and can only jump to states inside S. This allows the state space Λ to be
infinite while proving only finitely many states are actually accessible,
elegantly handling "essentially finite" machines.

**Key files:**
- `Mathlib.Computability.TuringMachine` — TM0 and TM1 models
- `Mathlib.Computability.TMToPartrec` — translation between TMs and partial recursive functions
- `Mathlib.Computability.Halting` — halting problem, decidability

**Paper:** "Formalizing Computability Theory via Partial Recursive Functions"
(ITP 2019). Covers primitive recursive functions, partial recursive functions,
universal partial recursive function, and undecidability of the halting problem.

**Repo:** https://github.com/digama0/mathlib-ITP2019

### What Mathlib Has

- Partial recursive functions with constructive encoding
- Turing machines (TM0, TM1, TM2)
- Rice's theorem
- Halting problem undecidability
- Translation between TMs and partial recursive functions

### What Mathlib Does NOT Have

- Formal definition of complexity classes (P, NP, PSPACE, etc.)
- Time-bounded computation
- Polynomial-time reductions
- NP-completeness
- Non-deterministic Turing machines
- Circuit complexity

## CSLib — The Lean Computer Science Library

CSLib (https://www.cslib.io/) is a new project aiming to be for computer
science what Mathlib is for mathematics. It is hosted under the official
`leanprover` GitHub organization.

### Scope and Roadmap

**6-month milestone:**
- Basic models of computation (lambda calculus, Turing machines)
- Basic machinery for complexity analysis of algorithms
- Written in "Boole", CSLib's framework for formal CS

**12-month milestone:**
- Formalization base covering proofs in an undergraduate algorithms textbook

**18-month milestone:**
- Randomized and approximation algorithm analysis
- Research-level algorithm complexity arguments

**By end of 2027:**
- Goal: substantially aid at least one foundational CS discovery

### Current Status (as of early 2026)

CSLib includes:
- Models of computation (λ-calculus, resource-bounded Turing machines)
- Algorithms and data structures with correctness and complexity proofs
- Hennessy-Milner Logic formalization
- Active development with regular contributions

**Paper:** "CSLib: The Lean Computer Science Library" (arXiv:2602.04846)
**Spine paper:** "Computer Science as Infrastructure" (arXiv:2602.15078)

### Key Difference from Mathlib

CSLib focuses on *computer science* specifically — algorithms, data structures,
complexity, concurrency, verification — while Mathlib focuses on pure
mathematics. They are complementary: CSLib builds on Mathlib's foundations.

## LeanMillenniumPrizeProblems — P vs NP Statement

The `lean-dojo/LeanMillenniumPrizeProblems` repository formalizes the
*statements* (not proofs!) of the Clay Millennium Prize Problems in Lean 4.

### P vs NP Formalization

The P ≠ NP formalization includes:
- P defined as languages decidable by deterministic polynomial-time TM2 machines
- NP defined via Cook's verifier-based definition
- Polynomial-time many-one reductions
- NP-completeness definition
- Several basic implications (closure under reduction)

The statement is verified with SafeVerify: no `unsafe`, no `partial`, no
axioms beyond `propext`, `Quot.sound`, and `Classical.choice`.

**Repo:** https://github.com/lean-dojo/LeanMillenniumPrizeProblems

## Zulip Discussions

The Lean Zulip has active threads on complexity theory formalization:
- "Computational Complexity Theory" thread in #general
- "Computability by Turing machines" thread in #new-members

Community members have discussed challenges including:
- How to define time complexity for Lean's TM models
- Whether to use TMs vs lambda calculus as the base model
- How to bridge Mathlib's computability module with actual complexity theory

## Sources

- [Mathlib4 TuringMachine docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine.html)
- [Carneiro ITP 2019 paper](https://arxiv.org/pdf/1810.08380)
- [CSLib website](https://www.cslib.io/)
- [CSLib roadmap](https://www.cslib.io/roadmap/)
- [CSLib paper](https://arxiv.org/abs/2602.04846)
- [CSLib GitHub](https://github.com/leanprover/cslib)
- [LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems)
- [Lean Zulip: Computational Complexity Theory](https://leanprover-community.github.io/archive/stream/113488-general/topic/Computational.20Complexity.20Theory.html)
