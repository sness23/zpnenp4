# Formalization of Computational Complexity Theory in Proof Assistants

A research survey of efforts to formalize computational complexity theory
(P vs NP, finite automata, Turing machines, NP-completeness) in Lean, Coq,
Isabelle/HOL, and other proof assistants.

## Documents

| Document | Description |
|----------|-------------|
| [01-overview.md](docs/01-overview.md) | High-level landscape and key players |
| [02-lean.md](docs/02-lean.md) | Lean 4 / Mathlib / CSLib formalizations |
| [03-coq.md](docs/03-coq.md) | Coq formalizations (Cook-Levin, undecidability) |
| [04-isabelle.md](docs/04-isabelle.md) | Isabelle/HOL formalizations |
| [05-finite-automata.md](docs/05-finite-automata.md) | Finite automata and regular languages across all systems |
| [06-p-vs-np.md](docs/06-p-vs-np.md) | The P vs NP problem: formalization status |
| [07-open-problems.md](docs/07-open-problems.md) | What remains to be done |
| [08-cook-levin-deep-dive.md](docs/08-cook-levin-deep-dive.md) | Deep dive into the Saarland Cook-Levin mechanization |
| [09-researchers.md](docs/09-researchers.md) | Researchers worldwide and their publication venues |
| [10-canada.md](docs/10-canada.md) | Canadian researchers and groups |

## Key Takeaways

- **Coq** is the most mature for complexity theory, with a full mechanized Cook-Levin theorem (Gäher & Kunze, ITP 2021)
- **Lean** has Turing machines in Mathlib (Mario Carneiro) and the new CSLib project targeting complexity theory by 2027
- **Isabelle/HOL** has universal Turing machines and computability theory (Xu, Zhang, Urban, ITP 2013)
- **P vs NP** has been formally *stated* in Lean 4 (LeanMillenniumPrizeProblems) but not proved in any system (obviously)
- **Finite automata** are well-covered in Coq (DFA, NFA, Myhill-Nerode, two-way automata) and Isabelle
