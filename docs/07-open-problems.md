# Open Problems and Future Directions

## What Has NOT Been Formalized

### Major Missing Results

1. **Karp's 21 NP-complete problems** — Only SAT has been shown NP-complete
   formally (in Coq). None of the classic reductions (SAT → 3SAT → CLIQUE →
   VERTEX-COVER → ...) have been mechanized.

2. **Time/Space Hierarchy Theorems** — These fundamental separation results
   (DTIME(n) ⊊ DTIME(n²), etc.) have not been formalized in any system.

3. **Savitch's Theorem** — NSPACE(f(n)) ⊆ DSPACE(f(n)²) — not formalized.

4. **Immerman-Szelepcsényi Theorem** — NSPACE(f(n)) = co-NSPACE(f(n)) — not
   formalized.

5. **Baker-Gill-Solovay Relativization** — The result showing that relativizing
   proofs cannot resolve P vs NP — not formalized.

6. **Circuit Complexity** — No formal treatment of Boolean circuits, circuit
   families, P/poly, NC, AC hierarchies in any proof assistant.

7. **Probabilistic Complexity** — BPP, RP, ZPP, and relationships like
   BPP ⊆ P/poly — not formalized.

8. **Interactive Proofs** — IP = PSPACE — not formalized.

9. **PCP Theorem** — The characterization of NP via probabilistically
   checkable proofs — not formalized. (This would be extremely challenging.)

### Missing Infrastructure

1. **Non-deterministic Turing machines as formal objects** — No system has a
   standalone formalization suitable for complexity theory. Everyone uses the
   verifier definition of NP instead.

2. **Oracle Turing machines** — Needed for relativization results and for
   defining the polynomial hierarchy. Not formalized.

3. **Space complexity** — No formal treatment of space-bounded computation
   in any system (PSPACE, L, NL, etc.).

4. **Alternating Turing machines** — Used in the characterization of the
   polynomial hierarchy. Not formalized.

5. **Polynomial hierarchy** — Σₚ, Πₚ levels — not formalized.

6. **Advice and non-uniform complexity** — P/poly, circuit families — not
   formalized.

## Challenges

### Why Is This Hard?

1. **Machine model engineering** — Turing machines are painful to work with
   formally. Every step requires handling tape positions, head movement,
   state transitions. The Saarland group's choice of λ-calculus L was
   motivated precisely by this difficulty.

2. **Polynomials everywhere** — Complexity theory constantly composes
   polynomials (poly(poly(n)) is still poly(n)). Tracking polynomial bounds
   through reductions is tedious but essential.

3. **Encoding issues** — "Standard" results like "the choice of encoding
   doesn't matter" are non-trivial to formalize. You need to show that
   reasonable encodings are polynomially related.

4. **Simulation overhead** — Showing that different machine models can
   simulate each other with at most polynomial overhead is technically
   demanding. Carneiro's work in Mathlib shows TMs ↔ recursive functions,
   but without explicit time bounds.

5. **Large proofs** — The Cook-Levin formalization is ~30,000 lines of Coq.
   More complex results (PCP theorem, IP=PSPACE) would be much larger.

## Promising Directions

### CSLib (Lean 4)

The most ambitious current effort. If CSLib delivers on its roadmap:
- 6 months: basic Turing machines and complexity analysis
- 12 months: undergraduate algorithms text coverage
- 18 months: research-level complexity arguments
- 2027: potential foundational CS discovery

CSLib's advantage is institutional backing (Lean FRO) and building on
Lean 4's mature infrastructure.

### Extending Saarland's Coq Library

The natural next steps from Cook-Levin:
- SAT → 3SAT reduction
- 3SAT → other NP-complete problems
- Space complexity classes
- Hierarchy theorems

The infrastructure is there; it's "just" a matter of doing the reductions.

### AI-Assisted Formalization

With tools like LeanDojo, AlphaProof, and similar AI theorem provers
improving rapidly, some of the tedious parts of complexity formalization
might become more tractable. The LeanMillenniumPrizeProblems project is
explicitly positioned as a target for AI-assisted theorem proving.

### Verified Complexity Analysis

Rather than formalizing complexity *theory*, another approach is to build
tools for verified complexity *analysis* of specific algorithms. Isabelle's
refinement framework and CSLib's Boole framework both target this.

## A Realistic Wishlist (Next 2-3 Years)

Based on current trajectories:

1. **Likely:** CSLib formalizes basic complexity classes in Lean 4
2. **Likely:** More NP-completeness reductions in Coq (3SAT, CLIQUE)
3. **Possible:** Time hierarchy theorem in Coq or Lean
4. **Possible:** NTM ↔ verifier equivalence formalized
5. **Possible:** Space complexity basics (PSPACE definition)
6. **Unlikely:** Circuit complexity lower bounds
7. **Unlikely:** PCP theorem
8. **Not happening:** P ≠ NP proof (formal or otherwise)

## Sources

- [CSLib Roadmap](https://www.cslib.io/roadmap/)
- [coq-library-complexity](https://github.com/uds-psl/coq-library-complexity)
- [Computational Complexity blog: Do We Need to Formalize?](https://blog.computationalcomplexity.org/2023/12/do-we-need-to-formalize.html)
- [LeanDojo](https://leandojo.org/)
