# Isabelle/HOL: Complexity Theory Formalization

## Universal Turing Machine (ITP 2013, AFP 2014)

The major Isabelle contribution to this space is by **Jian Xu, Xingyuan Zhang,
and Christian Urban**, published at ITP 2013.

### What Was Formalized

Following the textbook by Boolos, Burgess, and Jeffrey, they formalized:

1. **Turing machines** — basic definition and operations
2. **Abacus machines** — register machine model
3. **Recursive functions** — primitive and general recursive functions
4. **Universal Turing machine** — a concrete UTM that can simulate any TM
5. **Halting problem** — undecidability proof
6. **Turing decidability and computability** — formal definitions
7. **Reduction of decision problems** — framework for reductions

### The Three-Model Connection

The key contribution is connecting three computational models:

```
Recursive functions ←→ Abacus programs ←→ Turing machine programs
```

Each translation is verified, establishing the equivalence of these models.
The universal function is obtained by composing these translations.

### Archive of Formal Proofs Entry

The formalization is available in the Archive of Formal Proofs (AFP):
https://www.isa-afp.org/entries/Universal_Turing_Machine.html

Originally submitted in 2014, updated for modern Isabelle by Joosten in 2019.

**Paper:** [Mechanising Turing Machines and Computability Theory in Isabelle/HOL](https://link.springer.com/chapter/10.1007/978-3-642-39634-2_13)

## Automata Theory in Isabelle

### CAVA Project: Computer Aided Verification of Automata

The CAVA project formalized and verified key automata algorithms:

- **Epsilon-transition removal** — verified algorithm
- **Powerset construction** — NFA to DFA conversion
- **Hopcroft's algorithm** — DFA minimization
- **Büchi automata** — for model checking applications

### Finite Automata with Hereditarily Finite Sets

Lawrence Paulson formalized finite automata using hereditarily finite sets,
providing an alternative foundation that avoids issues with finite type
representations.

### Regular Expressions and Myhill-Nerode

Isabelle has AFP entries covering:
- Regular expressions with verified decision procedures
- The Myhill-Nerode theorem
- Verified lexical analyzers (Nipkow)
- Kleene algebra

## Runtime Analysis and Refinement

Isabelle has a unique contribution in **combining runtime analysis with
program refinement**:

- Framework for deriving while-programs from functional Isabelle/HOL programs
- Runtime analysis within the refinement framework
- Targets computation models that are "reasonable" from a complexity-theoretic
  perspective (polynomial-time overhead)

This is relevant to complexity theory because it provides a verified path from
high-level functional specifications to concrete programs with proven resource
bounds.

## What Isabelle Has vs. Doesn't Have

### Has
- Universal Turing machine (fully verified)
- Halting problem undecidability
- Three-model equivalence (TMs, abacus, recursive functions)
- Automata algorithms (NFA→DFA, minimization)
- Myhill-Nerode theorem
- Runtime analysis framework

### Doesn't Have
- Formal complexity classes (P, NP, etc.)
- Cook-Levin theorem
- NP-completeness results
- Non-deterministic Turing machines (as a formal object for complexity)
- Polynomial-time reductions

## Sources

- [Xu et al., ITP 2013](https://link.springer.com/chapter/10.1007/978-3-642-39634-2_13)
- [AFP: Universal Turing Machine](https://www.isa-afp.org/entries/Universal_Turing_Machine.html)
- [Paulson: Finite Automata using Hereditarily Finite Sets](https://www.cl.cam.ac.uk/~lp15/papers/Formath/automata.pdf)
- [Runtime Refinement in Isabelle/HOL](https://d-nb.info/1365997448/34)
