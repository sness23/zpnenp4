# Deep Dive: The Cook-Levin Theorem Mechanization

## Summary

The Cook-Levin theorem states that **SAT is NP-complete**: Boolean
satisfiability is in NP, and every problem in NP can be reduced to SAT in
polynomial time. This was first proved independently by Stephen Cook (1971)
and Leonid Levin (1973).

In 2021, **Lennard Gäher and Fabian Kunze** at Saarland University published
the first mechanized proof of the Cook-Levin theorem in any proof assistant,
using Coq. This was published at ITP 2021 (12th International Conference on
Interactive Theorem Proving).

A second, independent formalization was later done by **Frank J. Balbach** in
Isabelle/HOL, published in the Archive of Formal Proofs in January 2023.

---

## Part 1: The Computational Model — L

### Why Not Turing Machines?

The Saarland group made a deliberate choice to use the **weak call-by-value
λ-calculus L** as their primary computational model, rather than Turing
machines. The reasons:

1. **Program verification**: L programs are functional programs. Verifying
   that an L program computes a given function is similar to normal functional
   programming — pattern matching, recursion, composition. Turing machine
   programs, by contrast, require reasoning about tape positions, head
   movements, and state transitions at every step.

2. **Natural time measure**: Time in L is counted as the **number of
   β-reduction steps**. This is a clean, compositional measure — if `f` takes
   `p(n)` steps and `g` takes `q(n)` steps, then `f ∘ g` takes roughly
   `p(n) + q(n)` steps.

3. **Extraction from Coq**: The Saarland group built a verified extraction
   plugin that translates Coq functions to L terms, automatically deriving
   time bounds. This means they can write functions in Coq's native language
   and get L programs with verified complexity for free.

### How L Works

L is a minimal λ-calculus with three term constructors:

```
s, t ::= x        (variable)
       | λx.s     (abstraction)
       | s t      (application)
```

Evaluation is **call-by-value**: arguments are evaluated before substitution.
The reduction rules are standard β-reduction restricted to values (closed
abstractions):

```
(λx.s) v → s[v/x]    where v is a closed abstraction
```

**Time complexity** of a term `s` evaluating to `v` is the number of
β-reduction steps: `s ▷(k) v` means `s` evaluates to `v` in exactly `k` steps.

### Key Definitions in L

**Polynomial-time computable function:**
A function `f : X → Y` is `polyTimeComputable` if there exists an L-term `f_L`
and a polynomial `p` such that for all inputs `x`:
- `f_L` applied to the encoding of `x` evaluates to the encoding of `f(x)`
- The evaluation takes at most `p(|x|)` β-reduction steps
- where `|x|` is the size of the encoding of `x`

**The class P:**
A language (decidable predicate) `L ⊆ X` is in P if its characteristic
function is polyTimeComputable.

**The class NP:**
A language `L ⊆ X` is in NP if there exists a polynomial-time computable
verifier `V : X → cert → bool` and polynomials `p_time` and `p_cert` such that:
- `x ∈ L ↔ ∃ c. |c| ≤ p_cert(|x|) ∧ V(x, c) = true`
- `V` runs in time at most `p_time(|x| + |c|)`

**Polynomial-time many-one reduction:**
`A ≤_p B` if there exists a polyTimeComputable function `f` such that
`x ∈ A ↔ f(x) ∈ B`.

### The Reasonableness Theorem

A critical prerequisite: **L and Turing machines can simulate each other with
at most polynomial time overhead.** This was proved in a companion paper:

> "The Weak Call-By-Value λ-Calculus is Reasonable for Both Time and Space"
> — Forster, Kunze, Roth (POPL 2020)

And mechanized in Coq:

> "A Mechanised Proof of the Time Invariance Thesis for the Weak Call-By-Value
> λ-Calculus" — Forster, Kunze, Smolka, Wuttke (ITP 2021)

This ensures that complexity classes defined via L coincide with the standard
definitions via Turing machines.

---

## Part 2: The Reduction Chain

The proof that SAT is NP-hard proceeds through a chain of polynomial-time
reductions, each transforming one problem into another:

```
GenNP ≤_p TMGenNP ≤_p SingleTMGenNP ≤_p CC ≤_p BCC ≤_p FSAT ≤_p SAT
```

### Step 0: GenNP — The Generic NP Problem in L

**Definition:** An instance `(s, k, t)` is a yes-instance of GenNP if there
exists a list of Booleans `bs` with `|bs| ≤ k` such that the L-term `s`
applied to the encoding of `bs` halts in at most `t` β-reduction steps.

GenNP captures the essence of NP: given a verifier `s`, a certificate bound
`k`, and a time bound `t`, does a valid certificate exist?

**Key property:** Every NP problem reduces to GenNP. This is essentially by
definition — if `L ∈ NP` with verifier `V`, then `x ∈ L` iff
`(⌈V⌉, p_cert(|x|), p_time(|x|))` is a yes-instance of GenNP.

### Step 1: GenNP ≤_p TMGenNP — From L to Turing Machines

**TMGenNP definition:** A tuple `(Σ, M, input, k, t)` is a yes-instance if
there exists a tape content `tc` with `|tc| ≤ k` such that the Turing machine
`M` over alphabet `Σ` halts on `input ++ tc` within `t` steps.

This reduction translates L-computations into equivalent TM computations. It
relies on the **time invariance thesis**: the simulation of `t` L-steps by a
TM takes at most `poly(t)` TM steps.

The Saarland group previously built verified Turing machine simulators for L
programs, establishing this with explicit polynomial bounds.

### Step 2: TMGenNP ≤_p SingleTMGenNP — Multi-tape to Single-tape

Standard simulation: a `k`-tape TM can be simulated by a single-tape TM with
at most quadratic slowdown (storing all tapes interleaved on one tape).

### Step 3: SingleTMGenNP ≤_p CC — Covering Cards

This is the most novel part of the formalization. **Covering cards (CC)** are
an intermediate representation that uniformly encodes TM tape cells.

**The idea:** A TM configuration at time `t` is a sequence of tape cells, each
containing a symbol, and exactly one cell also containing the head position
and current state. A **covering card** is a triple `(a, b, c)` that describes
a constraint: if three consecutive cells at time `t` have symbols `a₁, a₂, a₃`,
then at time `t+1` the middle cell can have certain values depending on the
transition function.

The CC problem asks: given a set of covering cards (derived from the TM's
transition function) and initial/final conditions, does a valid tiling exist?

**Why this intermediate step?** Covering cards factor out the combinatorial
essence of the TM-to-SAT encoding. The relationship between covering cards and
SAT is purely combinatorial (no more TM semantics), making the final reduction
cleaner.

### Step 4: CC ≤_p BCC — Binary Covering Cards

Covering cards over arbitrary alphabets are reduced to binary covering cards
(alphabet {0, 1}), by encoding each symbol as a binary string.

### Step 5: BCC ≤_p FSAT — To Flat SAT

Binary covering cards are encoded as propositional formulas. Each card
constraint becomes a clause. Variables represent the contents of cells at each
time step.

**FSAT** uses a "flat" representation where variables are natural numbers and
formulas are lists of clauses (lists of literals).

### Step 6: FSAT ≤_p SAT — To Standard SAT

A straightforward syntactic transformation from the flat representation to the
standard inductive CNF definition.

### The Full Picture

```
     Every NP problem
           |
           | (by definition of NP)
           v
        GenNP            "does a certificate exist for this L-verifier?"
           |
           | (L → TM simulation, time invariance)
           v
       TMGenNP           "does a certificate exist for this TM?"
           |
           | (multi-tape → single-tape simulation)
           v
    SingleTMGenNP        "does a certificate exist for this 1-tape TM?"
           |
           | (TM transitions → covering constraints)
           v
          CC              "does a valid tiling exist?"
           |
           | (alphabet encoding)
           v
         BCC              "does a valid binary tiling exist?"
           |
           | (constraints → clauses)
           v
         FSAT             "is this flat CNF formula satisfiable?"
           |
           | (syntactic cleanup)
           v
         SAT              "is this CNF formula satisfiable?"
```

Each arrow is a verified polynomial-time many-one reduction.

---

## Part 3: Tracking Polynomial Bounds

One of the most technically demanding aspects of the formalization is ensuring
that **every reduction runs in polynomial time** and that **polynomial bounds
compose correctly**.

### The Polynomial Tracking Strategy

The Saarland group uses several techniques:

1. **Explicit polynomial witnesses**: Each reduction comes with an explicit
   polynomial `p` bounding its running time. These are concrete polynomials
   (e.g., `3n² + 5n + 7`), not existential witnesses.

2. **Composition lemma**: If `f` runs in time `p(n)` and `g` runs in time
   `q(n)`, then `g ∘ f` runs in time `q(p(n))`, which is still polynomial.
   This is formalized and used at each composition step.

3. **Size bounds**: Each reduction also comes with a bound on the output size
   as a function of input size. This is necessary because the next reduction's
   time depends on its input size.

4. **Certified extraction**: For reductions implemented in Coq and extracted
   to L, the extraction plugin automatically derives time bounds, reducing the
   manual proof burden.

### The PolyBounds Module

The file `PolyBounds.v` contains infrastructure for:
- Representing polynomials (as coefficient lists or as explicit functions)
- Proving that compositions of polynomials are polynomial
- Bounding sizes of intermediate encodings
- Automated tactics for polynomial arithmetic

---

## Part 4: The Coq Formalization

### Scale and Structure

The **complexity library** (`coq-library-complexity`) contains the full
formalization. Key statistics:

- **~30,000+ lines of Coq** for the complexity library itself
- **~19,100 lines** for the verified Turing machine programming framework
  (a dependency)
- Built on top of the **Coq Library of Undecidability Proofs** (another
  ~40,000+ lines)
- **802 commits** over 5 years (2017-2022)
- **5 primary contributors**: Fabian Kunze, Lennard Gäher, Maxi Wuttke,
  Yannick Forster, Stefan Haan

### Module Organization

```
coq-library-complexity/
├── Complexity/          # Basic complexity notions for L
│   ├── Definitions.v    # P, NP, polyTimeComputable, reductions
│   ├── ...
├── HierarchyTheorem/    # Time hierarchy theorem
│   ├── ...
├── NP/                  # NP-hardness and completeness
│   ├── SAT/             # Cook-Levin theorem
│   │   ├── CookLevin.v  # Main theorem statement
│   │   ├── GenNP.v      # Generic NP problem
│   │   ├── SharedSAT.v  # Shared SAT definitions
│   │   ├── FSAT.v       # Flat SAT
│   │   ├── SAT.v        # Standard SAT
│   │   ├── kSAT.v       # k-SAT variants
│   │   └── ...
│   ├── Clique/          # Clique problem reductions
│   │   ├── Clique.v
│   │   ├── FlatClique.v
│   │   ├── kSAT_to_Clique.v
│   │   └── ...
│   └── ...
├── L/                   # L-calculus infrastructure
│   ├── AbstractMachines/ # Universal machines, resource analysis
│   └── TM/              # TM concepts computed in L
├── TM/                  # Turing machine definitions and theory
│   ├── ...              # Computability, resource bounds
├── Libs/                # Shared utilities
│   ├── PolyBounds.v     # Polynomial arithmetic and tracking
│   ├── Tactics.v        # Custom proof tactics
│   └── ...
└── overview.v           # Summary of all results
```

### Key Dependencies

The formalization depends on:

1. **Coq Library of Undecidability Proofs** (`coq-library-undecidability`)
   — provides the basic computability framework, many-one reductions between
   undecidable problems, and the L-calculus infrastructure

2. **MetaCoq** — used by the certified extraction plugin to translate Coq
   functions to L terms with verified time bounds

3. **Ssreflect/MathComp** — used in some parts for finite type reasoning

### Compilation

The formalization requires **Coq 8.16** (later branch) or **Coq 8.12**
(original branch). Compilation is resource-intensive due to the large
dependency chain.

---

## Part 5: Additional Results in the Library

### Time Hierarchy Theorem

The library also contains a formalization of the **time hierarchy theorem**:
if `f(n) = o(g(n))` and `g` is time-constructible, then
`DTIME(f(n)) ⊊ DTIME(g(n))`. This is the first mechanized proof of this
fundamental separation result.

### NP-Completeness of Clique

Beyond Cook-Levin, the library formalizes reductions:
- **kSAT → Clique**: showing that the Clique problem is NP-hard
- **kSAT → FlatClique**: a flattened representation variant
- **kSAT → SAT**: connecting k-SAT to general SAT

### #P (Sharp-P)

The file `SharpP.v` suggests work on counting complexity, though this appears
to be at an early stage.

---

## Part 6: The Isabelle/HOL Formalization (Balbach, 2023)

For comparison, Frank J. Balbach independently formalized the Cook-Levin
theorem in Isabelle/HOL, published in the Archive of Formal Proofs in
January 2023 (updated February 2026).

### Key Differences from the Coq Version

| Aspect | Coq (Gäher & Kunze) | Isabelle (Balbach) |
|--------|---------------------|--------------------|
| Computational model | λ-calculus L + TMs | Turing machines only |
| TM variant | Multi-tape, then single | Multi-tape, then oblivious 2-tape |
| Reduction strategy | Via covering cards | Via oblivious TM encoding |
| Textbook followed | Custom approach | Arora & Barak |
| P and NP defined using | L-calculus | Turing machines |
| Self-contained | No (large dependency chain) | More self-contained |
| Published | ITP 2021 (peer-reviewed) | AFP 2023 (community-reviewed) |

### Balbach's Approach

Balbach follows Arora and Barak's textbook more closely:

1. Defines deterministic multi-tape Turing machines
2. Defines P and NP directly in terms of TMs
3. Shows every polynomial-time computation can be performed by a **two-tape
   oblivious Turing machine** (one where the head movement depends only on
   input length, not input content)
4. Reduces NP problems to SAT by encoding the oblivious TM's computation
   as a CNF formula

The use of oblivious TMs is a different (and arguably more standard) technique
than the Saarland group's covering cards approach.

### Structure

The Isabelle formalization comprises **18 modules** organized into sessions:
- Basics and symbol operations
- Turing machine definitions
- Satisfiability definitions
- Obliviousness proofs
- The reduction mechanism

---

## Part 7: The Broader Research Program

The Cook-Levin formalization is part of a larger research program at Saarland
University, spanning roughly 2015-2022, to formalize the foundations of
computability and complexity theory in Coq.

### Timeline of Key Publications

| Year | Venue | Result | Authors |
|------|-------|--------|---------|
| 2017 | ITP | Weak CBV λ-calculus as computation model | Forster, Smolka |
| 2017 | — | PCP reductions in Coq | Forster et al. |
| 2018 | APLAS | Verified λ-calculus abstract machines | Kunze, Smolka, Forster |
| 2019 | ITP | Certified extraction with time bounds | Forster, Kunze |
| 2019 | ITP | Computability via partial recursive functions | Carneiro (Lean) |
| 2020 | POPL | L is reasonable for time and space | Forster, Kunze, Roth |
| 2021 | ITP | Time invariance thesis mechanized | Forster, Kunze, Smolka, Wuttke |
| 2021 | ITP | **Cook-Levin theorem** | Gäher, Kunze |
| 2022 | ITP | Synthetic Kolmogorov complexity | (Saarland group) |
| 2023 | AFP | Cook-Levin in Isabelle | Balbach |

### What Made It Possible

The Cook-Levin formalization was feasible because of years of prior
infrastructure building:

1. **L-calculus framework** (2017) — the computational model
2. **Certified extraction** (2019) — automatic translation Coq → L with time bounds
3. **Verified TM programming** (2018, ~19,100 lines) — Turing machine infrastructure
4. **Reasonableness theorem** (2020) — L ↔ TM polynomial equivalence
5. **Time invariance mechanization** (2021) — the formal bridge between models
6. **Undecidability library** (~40,000 lines) — basic reductions and computability

Without this infrastructure, the Cook-Levin proof would have been
impractically large.

---

## Part 8: What's Still Missing

Even with the Cook-Levin theorem mechanized, much of textbook complexity
theory remains unformalized:

### Immediate Extensions
- 3SAT NP-completeness (reduction from SAT — should be straightforward)
- More NP-complete problems from Karp's list
- co-NP and the relationship P ⊆ NP ∩ co-NP

### Medium-Term Goals
- Space complexity classes (L, NL, PSPACE)
- Savitch's theorem (NSPACE(f) ⊆ DSPACE(f²))
- The polynomial hierarchy (Σ_k^P, Π_k^P)
- Ladner's theorem (if P ≠ NP, there exist NP-intermediate problems)

### Hard Targets
- IP = PSPACE
- PCP theorem
- Circuit lower bounds
- Derandomization (BPP vs P)

---

## Sources

### Primary Papers
- [Gäher & Kunze: Cook-Levin in Coq (ITP 2021)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.20)
- [Gäher & Kunze: Cook-Levin PDF](https://www.ps.uni-saarland.de/Publications/documents/GaeherKunze_2021_Cook-levin.pdf)
- [Gäher thesis: Towards a Formal Proof of the Cook-Levin Theorem](https://www.ps.uni-saarland.de/~gaeher/files/thesis-gaeher.pdf)

### Foundation Papers
- [Forster & Smolka: L as Model of Computation (ITP 2017)](https://link.springer.com/chapter/10.1007/978-3-319-66107-0_13)
- [Forster, Kunze, Roth: L Reasonable for Time and Space (POPL 2020)](https://arxiv.org/abs/1902.07515)
- [Forster et al.: Time Invariance Thesis Mechanised (ITP 2021)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.19)
- [Forster et al.: Certified Extraction with Time Bounds (ITP 2019)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2019.17)
- [Forster et al.: Verified TM Programming](https://www.ps.uni-saarland.de/Publications/documents/ForsterEtAl_2019_VerifiedTMs.pdf)

### Code Repositories
- [coq-library-complexity](https://github.com/uds-psl/coq-library-complexity)
- [cook-levin (static snapshot)](https://github.com/uds-psl/cook-levin)
- [coq-library-undecidability](https://github.com/uds-psl/coq-library-undecidability)
- [Cook-Levin documentation](https://uds-psl.github.io/cook-levin/)
- [Gäher thesis documentation](https://uds-psl.github.io/ba-gaeher/)

### Isabelle Formalization
- [Balbach: Cook-Levin in Isabelle (AFP 2023)](https://www.isa-afp.org/entries/Cook_Levin.html)
- [Balbach: Cook-Levin AFP document](https://www.isa-afp.org/browser_info/current/AFP/Cook_Levin/document.pdf)

### Blog / Commentary
- [Computational Complexity blog: Do We Need to Formalize?](https://blog.computationalcomplexity.org/2023/12/do-we-need-to-formalize.html)
