# Overview: Formalizing Computational Complexity Theory

## The Landscape

Formalizing computational complexity theory in proof assistants is one of the
harder challenges in formal mathematics. Unlike areas like algebra or analysis
where Mathlib and similar libraries have made enormous progress, complexity
theory requires formalizing:

1. **Models of computation** (Turing machines, lambda calculi, circuit models)
2. **Resource bounds** (time and space as functions of input size)
3. **Complexity classes** (P, NP, PSPACE, etc.)
4. **Reductions** (polynomial-time many-one reductions)
5. **Completeness results** (Cook-Levin, NP-completeness of specific problems)

The difficulty is that even defining "polynomial time" formally requires
careful treatment of encoding, machine models, and their equivalences.

## Key Research Groups and People

### Saarland University (UdS-PSL) — Coq
The most prolific group in this space. Key people:
- **Yannick Forster** — synthetic computability, undecidability library
- **Gert Smolka** — regular languages, two-way automata, computability
- **Fabian Kunze** — complexity library, Cook-Levin formalization
- **Lennard Gäher** — Cook-Levin theorem mechanization
- **Christian Doczkal** — regular languages, Myhill-Nerode

They use the call-by-value λ-calculus L as their computational model rather
than Turing machines directly, which simplifies program verification.

### Mario Carneiro — Lean / Mathlib
- Formalized Turing machines (TM0, TM1, TM2) in Mathlib
- Formalized computability theory via partial recursive functions
- Published at ITP 2019: "Formalizing Computability Theory via Partial Recursive Functions"

### CSLib Project — Lean 4
- Official Lean computer science library (cslib.io)
- Hosted under leanprover GitHub organization
- Roadmap includes complexity theory formalization by 2027
- Led by the Lean community with backing from the Lean FRO

### LeanDojo — Lean 4
- Formalized statements of all Millennium Prize Problems in Lean 4
- Including a formal statement of P ≠ NP (and P = NP)

### Jian Xu, Xingyuan Zhang, Christian Urban — Isabelle/HOL
- Mechanized Turing machines and computability theory
- Universal Turing machine formalization
- Published at ITP 2013, formalization in Archive of Formal Proofs

## State of the Art Summary

| What | Coq | Lean | Isabelle |
|------|-----|------|----------|
| Turing machines | ✅ (via L + TMs) | ✅ (Mathlib TM0/TM1/TM2) | ✅ (AFP entry) |
| Universal TM | ✅ | Partial | ✅ |
| Halting problem undecidability | ✅ | ✅ | ✅ |
| Complexity class P | ✅ | ✅ (statement) | ❌ |
| Complexity class NP | ✅ | ✅ (statement) | ❌ |
| Cook-Levin theorem | ✅ (full proof) | ❌ | ❌ |
| NP-completeness reductions | ✅ (several) | ❌ | ❌ |
| Finite automata (DFA/NFA) | ✅ (extensive) | Partial | ✅ |
| Myhill-Nerode theorem | ✅ | ❌ | ✅ |
| Regular expressions | ✅ | Partial | ✅ |
| P vs NP formal statement | ❌ | ✅ (LeanMillennium) | ❌ |

## Sources

- [Mathlib Computability.TuringMachine](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine.html)
- [CSLib: The Lean Computer Science Library](https://arxiv.org/abs/2602.04846)
- [Cook-Levin in Coq (ITP 2021)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.20)
- [Carneiro, ITP 2019](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2019.12)
- [Xu et al., ITP 2013](https://link.springer.com/chapter/10.1007/978-3-642-39634-2_13)
- [LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems)
