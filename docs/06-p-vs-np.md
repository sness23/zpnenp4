# P vs NP: Formalization Status

## The Problem

P vs NP asks whether every problem whose solution can be *verified* in
polynomial time can also be *solved* in polynomial time. It is one of the
seven Clay Millennium Prize Problems ($1M prize).

Formalizing even the *statement* of P ≠ NP requires:
1. A formal model of computation (Turing machines or equivalent)
2. A formal definition of "polynomial time"
3. A formal definition of nondeterministic polynomial time (or verifiers)
4. Enough infrastructure to state the separation

## Formal Statements

### Lean 4: LeanMillenniumPrizeProblems

The most complete formal statement exists in Lean 4, in the
`lean-dojo/LeanMillenniumPrizeProblems` repository.

**How P is defined:**
- Languages over a finite alphabet
- A language is in P if there exists a deterministic TM2 machine that decides
  it in polynomial time

**How NP is defined:**
- Cook's verifier-based definition: a language L is in NP if there exists a
  polynomial-time deterministic TM2 machine V and a polynomial p such that:
  - x ∈ L ↔ ∃ certificate c with |c| ≤ p(|x|) and V accepts (x, c)

**Additional formalized concepts:**
- Polynomial-time many-one reductions
- NP-completeness (NP-hard ∧ in NP)
- Closure of NP under reductions
- Basic implications

**Verification:** SafeVerify checks that no `unsafe`, `partial`, or
non-standard axioms are used.

**Repo:** https://github.com/lean-dojo/LeanMillenniumPrizeProblems

### Coq: Implicit in Cook-Levin

The Saarland Cook-Levin formalization (Gäher & Kunze) necessarily includes
formal definitions of P, NP, and NP-completeness, though the focus is on
the theorem rather than the problem statement.

Their definitions use L (call-by-value λ-calculus) rather than Turing machines:
- **P**: languages decidable in polynomial number of L-reduction steps
- **NP**: languages with polynomial-time L-verifiers

## Why Formalizing the Statement Matters

Even without a proof of P ≠ NP (which nobody has), formalizing the statement
is valuable because:

1. **Precision** — forces you to resolve ambiguities in the informal statement
   (which encoding? which machine model? how exactly is "polynomial" defined?)
2. **Infrastructure** — building the definitions of P, NP, reductions, etc.
   creates the foundation for formalizing related results
3. **Verification target** — if someone claims a proof, having a formal
   statement ready means the proof can be checked

### The Encoding Problem

One subtle issue: P vs NP is often stated for "decision problems" or
"languages," but the formal details of how inputs are encoded matter.
Different formalizations handle this differently:

- **Lean (LeanMillennium):** Languages over a finite alphabet, with explicit
  encoding functions
- **Coq (Saarland):** Languages are predicates on L-terms, with encoding
  handled by the L-calculus framework

These should be equivalent by standard simulation theorems, but formally
proving this equivalence is itself non-trivial work.

## NP-Completeness Results

### Formalized (Coq only)

The Cook-Levin theorem proves SAT is NP-complete. The Saarland library also
includes reductions showing NP-hardness of additional problems in the
undecidability library.

### Not Yet Formalized (in any system)

- 3SAT is NP-complete (reduction from SAT)
- CLIQUE is NP-complete
- VERTEX-COVER is NP-complete
- SUBSET-SUM is NP-complete
- HAMILTONIAN-PATH is NP-complete
- Karp's 21 NP-complete problems (none fully formalized)

## Non-Deterministic Turing Machines

A key related concept. NTMs are used in the standard textbook definition of NP:
L ∈ NP iff there exists an NTM that decides L in polynomial time.

**Formalization status:**
- **Lean:** No formal NTM definition in Mathlib. The LeanMillennium project
  uses the verifier definition of NP instead.
- **Coq:** No standalone NTM formalization. The Saarland group uses L-verifiers
  for NP. Turing machines appear as an intermediate step in Cook-Levin.
- **Isabelle:** No NTM formalization.

The verifier definition is equivalent to the NTM definition (by a standard
theorem), but this equivalence has not been formally verified in any system.

## What Would It Take to Formalize P ≠ NP?

Obviously, we'd need a proof first. But assuming one existed, the formal
infrastructure would need:

1. ✅ Formal definitions of P and NP (done in Lean and Coq)
2. ✅ Basic properties of complexity classes (partially done)
3. ❌ Diagonalization/separation techniques for complexity classes
4. ❌ Circuit lower bounds (if using the circuit complexity approach)
5. ❌ Relativization barriers (Baker-Gill-Solovay)
6. ❌ Natural proofs barrier (Razborov-Rudich)
7. ❌ Algebrization barrier (Aaronson-Wigderson)

The barriers suggest that any proof would need genuinely new techniques,
which means the formal infrastructure for a proof doesn't exist yet either.

## Sources

- [LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems)
- [Cook-Levin in Coq](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.20)
- [Computational Complexity blog: Do We Need to Formalize?](https://blog.computationalcomplexity.org/2023/12/do-we-need-to-formalize.html)
- [motanova84/P-NP (complexity classes in Lean)](https://github.com/motanova84/P-NP)
