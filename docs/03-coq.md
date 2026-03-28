# Coq: Complexity Theory Formalization

Coq (now also called Rocq) has the most mature formalization of computational
complexity theory of any proof assistant, primarily due to the Saarland
University Programming Systems Lab (UdS-PSL).

## The Saarland Approach: L as Computational Model

Rather than formalizing Turing machines directly, the Saarland group uses the
**call-by-value λ-calculus L** as their primary model of computation. This is a
deliberate design choice with significant advantages:

- **Program verification is easier** — L programs are functional programs, much
  closer to Coq's own language than Turing machine programs
- **Resource bounds are cleaner** — counting β-reduction steps gives a natural
  time measure
- **Compositionality** — L programs compose naturally, unlike TM programs

The tradeoff is that for results like Cook-Levin (NP-hardness of SAT), you
eventually need to relate L-computations to a more "hardware-like" model,
which adds complexity to those specific proofs.

## Cook-Levin Theorem (ITP 2021)

**The landmark result.** Lennard Gäher and Fabian Kunze mechanized the
Cook-Levin theorem — the NP-completeness of SAT — in Coq. This was the
**first mechanization of a major computational complexity theorem** with
respect to a concrete computational model.

### What Was Formalized

1. **Time complexity in L** — formal definition of time-bounded computation
2. **The class NP** — defined via polynomial-time verifiers in L
3. **Polynomial-time reductions** — formal definition and basic properties
4. **SAT** — Boolean satisfiability formalized as a language
5. **NP-hardness of SAT** — the full Cook-Levin proof

### The Proof Strategy

The proof proceeds through a reduction chain:

```
L-programs → (encode as) → Turing machine configurations → (encode as) → SAT instances
```

Turing machines serve as an **intermediate representation** — L computations
are first translated to TM computations (which have simpler step-by-step
structure), then TM computation histories are encoded as SAT instances.

### Technical Details

- Uses multi-tape Turing machines as the intermediate model
- Polynomial bounds are tracked throughout the reduction chain
- The formalization is approximately 30,000 lines of Coq
- Built on top of the Coq Library of Undecidability Proofs

**Paper:** [Mechanising Complexity Theory: The Cook-Levin Theorem in Coq](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.20)
**Code:** https://github.com/uds-psl/cook-levin
**Library:** https://github.com/uds-psl/coq-library-complexity

## Coq Library of Undecidability Proofs

The complexity library builds on the larger **Coq Library of Undecidability
Proofs** (also from Saarland), which formalizes:

- Many-one reductions between undecidable problems
- Post's correspondence problem (PCP)
- Halting problem for various models
- Undecidability of first-order logic
- Rice's theorem
- Connections between different computational models

**Repo:** https://github.com/uds-psl/coq-library-undecidability

## Synthetic Computability and Complexity

The Saarland group pioneered **synthetic computability** in Coq — using Coq's
own type theory as the model of computation rather than encoding an external
model. In this approach:

- A function is "computable" if it can be written as a Coq function
- Undecidability results come from logical independence rather than
  diagonalization on an explicit machine model

This gives elegant, short proofs of classical computability results, but the
"synthetic" approach requires care when connecting to concrete complexity
(where you need explicit resource bounds).

**Paper:** "Synthetic Kolmogorov Complexity in Coq" (ITP 2022)

## Regular Languages and Finite Automata in Coq

### Doczkal & Smolka: Constructive Regular Languages

Christian Doczkal and Gert Smolka built an extensive formalization of regular
language theory in Coq/Ssreflect (~3000 lines):

- **DFA and NFA** — deterministic and nondeterministic finite automata
- **Regular expressions** — with decision procedures
- **Myhill-Nerode theorem** — constructive refinement
- **Two-way automata** — with verified translations to one-way automata
- **WS1S** — weak monadic second-order logic of one successor
- **Closure properties** — union, intersection, complement, concatenation, star
- **Minimization** — DFA minimization algorithm with uniqueness proof
- **Decidability** — equivalence of all representations is decidable

All translations between representations are computable functions, not just
existence proofs.

**Paper:** "Regular Language Representations in the Constructive Type Theory of Coq"
(Journal of Automated Reasoning, 2018)
**Code:** https://github.com/palmskog/coq-reglang

### Two-Way Automata (Doczkal & Smolka, 2016)

Extends the above to two-way finite automata with verified upper bounds on
the state blowup when converting to one-way automata.

### RGCoq: Regular Grammars

A separate project formalizing regular grammars and their equivalence with
finite automata.

**Code:** https://github.com/simasgrilo/RGCoq

## What Coq Has That Others Don't

1. **Cook-Levin theorem** — the only proof assistant with this result
2. **Extensive reduction library** — many NP-hardness and undecidability reductions
3. **Two computational models connected** — L and Turing machines with formal
   equivalence for complexity purposes
4. **Rich automata theory** — DFA, NFA, two-way automata, Myhill-Nerode, WS1S
5. **Synthetic computability** — an alternative foundational approach

## Sources

- [Cook-Levin in Coq (ITP 2021)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.20)
- [Cook-Levin paper PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol193-itp2021/LIPIcs.ITP.2021.20/LIPIcs.ITP.2021.20.pdf)
- [Gäher's thesis: Towards a Formal Proof of the Cook-Levin Theorem](https://www.ps.uni-saarland.de/~gaeher/files/thesis-gaeher.pdf)
- [coq-library-complexity](https://github.com/uds-psl/coq-library-complexity)
- [coq-library-undecidability](https://github.com/uds-psl/coq-library-undecidability)
- [Synthetic Kolmogorov Complexity (ITP 2022)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2022.12)
- [Regular Language Representations in Coq](https://link.springer.com/article/10.1007/s10817-018-9460-x)
- [coq-reglang](https://github.com/palmskog/coq-reglang)
- [Two-Way Automata in Coq](https://www.ps.uni-saarland.de/Publications/documents/DoczkalSmolka_2016_Two-Way.pdf)
