# Canadian Researchers in Computability/Complexity Formalization

## University of Ottawa — Turing Categories in Coq

The most directly relevant Canadian work on formalizing computability theory.

### Amy P. (Patricia) Felty
- **Affiliation:** School of EECS, University of Ottawa
- **Focus:** Formal methods, proof assistants, Coq, formalization of
  category-theoretic computability
- **Key paper:** "Formalizing Abstract Computability: Turing Categories in Coq"
  (LSFA 2017, ENTCS vol. 338, pp. 203-218, 2018)
- **Website:** https://www.site.uottawa.ca/~afelty/

### Philip J. Scott
- **Affiliation:** Department of Mathematics and Statistics, University of Ottawa
- **Focus:** Category theory, lambda calculus, logic, computability
- **Key paper:** "Formalizing Abstract Computability: Turing Categories in Coq"
  (LSFA 2017)
- **Website:** https://www.site.uottawa.ca/~phil/
- **Venues:** LSFA, ENTCS, MSCS

### Polina Vinogradova
- **Affiliation:** PhD from University of Ottawa (now in industry)
- **Focus:** PhD research on formalization of category-theoretic proofs
  related to abstract computation in Coq
- **Key paper:** "Formalizing Abstract Computability: Turing Categories in Coq"
  (LSFA 2017)

### The Turing Categories Approach

Rather than formalizing Turing machines directly, the Ottawa group takes a
**categorical** approach to computability:

- **Restriction categories** (Cockett & Lack) provide an abstract framework
  for partial maps
- **Turing categories** (Cockett & Hofstra) extend restriction categories
  with a "Turing object" that acts as a universal object (analogous to
  natural numbers in classical computability)
- In a Turing category, versions of the **s-m-n theorem** and **recursion
  theorem** hold abstractly
- This captures computability at a level that includes Turing machines,
  partial recursive functions, lambda calculus, and combinatory logic as
  special cases

The Ottawa group formalized this in Coq, building on existing category
theory libraries, and instantiated it with partial recursive functions.

**Published in:** Electronic Notes in Theoretical Computer Science (ENTCS)

---

## University of Calgary — Turing Categories (Theory)

### J. Robin B. Cockett
- **Affiliation:** Department of Computer Science, University of Calgary
- **Focus:** Category theory, restriction categories, Turing categories,
  abstract computability — the theoretical foundations that the Ottawa
  group formalizes
- **Key papers:**
  - "Introduction to Turing categories" (with Pieter Hofstra, APAL 2008)
  - "Categories and Computability" (lecture notes)
  - "Abstract Computability" (multiple talks/papers)
- **Venues:** Annals of Pure and Applied Logic, MSCS
- **Website:** https://cspages.ucalgary.ca/~robin/
- **Note:** Cockett is the theoretician; the Coq formalization was done by
  the Ottawa collaborators

### Chad Nester
- **Affiliation:** University of Calgary (PhD student with Cockett)
- **Focus:** Turing categories and realizability
- **Key paper:** "Turing Categories and Realizability" (with Cockett)

---

## University of Victoria (UVic) — Complexity Theory (Not Formalization)

UVic has a strong **complexity theory group**, but their work is on proving
complexity results directly rather than formalizing them in proof assistants.
However, they work on exactly the kind of results that formalization efforts
aim to mechanize.

### Bruce Kapron
- **Affiliation:** Professor, Department of Computer Science, UVic
- **Focus:** Logic in computer science, cryptography, foundations of
  security, verification, computational complexity
- **Contact:** bmkapron@uvic.ca
- **Note:** Kapron's work on logic and verification is the closest to
  formalization at UVic, but no published work using Coq/Lean/Isabelle
  for complexity theory was found

### Sajin Koroth
- **Affiliation:** Assistant Professor, Department of Computer Science, UVic
- **Focus:** Circuit complexity, communication complexity, depth lower bounds
- **Key results:**
  - Lower bounds for the KRW conjecture (Karchmer-Raz-Wigderson)
  - Cutting Planes proof complexity
  - Branching program size characterization via projective dimension
- **Background:** PhD from IIT Madras (IBM India Outstanding PhD Thesis Award),
  postdoc at SFU and University of Haifa, Simons program at UC Berkeley
- **Website:** https://web.uvic.ca/~skoroth/
- **Venues:** CCC, STOC, FOCS, ECCC

### Zhenjian Lu
- **Affiliation:** Assistant Professor, Department of Computer Science, UVic
- **Focus:** Computational complexity, circuit complexity, meta-complexity,
  Kolmogorov complexity, average-case complexity, cryptography
- **Key results (2024-2025):**
  - "Synergies Between Complexity Theory and Nondeterministic Kolmogorov
    Complexity" (2025)
  - "Hardness of Computing Nondeterministic Kolmogorov Complexity" (2025)
  - "Exact Search-To-Decision Reductions for Time-Bounded Kolmogorov
    Complexity" (2024)
- **Background:** PhD from SFU (advised by Valentine Kabanets and Andrei
  Bulatov), postdocs at Oxford and Warwick, Simons Institute fellow
- **Website:** https://luzhenjian.github.io/
- **Venues:** CCC, STOC, FOCS, ECCC

### Valerie King
- **Affiliation:** Professor, Department of Computer Science, UVic
- **Focus:** Graph algorithms, randomized algorithms, fault-tolerant
  distributed computing

### UVic as a Potential Formalization Site

UVic's complexity group (Koroth on circuit complexity, Lu on Kolmogorov/meta-
complexity, Kapron on logic/verification) has the theoretical expertise that
would pair well with formalization work. In particular:

- **Koroth's circuit lower bounds** are the kind of results that would be
  very valuable to formalize (circuit complexity has no formalizations in
  any proof assistant)
- **Lu's Kolmogorov complexity** work connects to the Saarland group's
  "Synthetic Kolmogorov Complexity in Coq" (ITP 2022)
- **Kapron's verification background** provides methodological overlap

However, no active formalization projects were found at UVic as of this
research.

---

## Other Canadian Connections

### Valentine Kabanets (Simon Fraser University)
- Zhenjian Lu's PhD advisor at SFU
- Works on computational complexity, derandomization, circuit complexity
- Not directly involved in formalization but works on results relevant to it

### Toniann Pitassi (Columbia, formerly University of Toronto)
- Major complexity theorist (proof complexity, circuit complexity, fairness)
- Now at Columbia but was long at University of Toronto
- Her proof complexity results would be natural formalization targets

---

## Summary

| Institution | Researchers | Relevance |
|-------------|------------|-----------|
| **U Ottawa** | Felty, Scott, Vinogradova | **Direct:** Formalized Turing categories in Coq |
| **U Calgary** | Cockett, Nester | **Foundational:** Theory behind the Ottawa formalization |
| **UVic** | Kapron, Koroth, Lu, King | **Potential:** Strong complexity theory, no formalization yet |
| **SFU** | Kabanets | **Adjacent:** Complexity theory, no formalization |

The Ottawa group is the only Canadian team with published formalization of
computability concepts in a proof assistant. UVic has the strongest
complexity theory group but hasn't (yet) engaged with formalization.

## Sources

- [Felty, Scott, Vinogradova: Turing Categories in Coq (LSFA 2017)](https://www.site.uottawa.ca/~phil/papers/FormalizingAbstComp.ver33.pdf)
- [Turing Categories in Coq (ScienceDirect)](https://www.sciencedirect.com/science/article/pii/S1571066118300793)
- [Cockett & Hofstra: Introduction to Turing Categories](https://philpapers.org/rec/COCITT-3)
- [Sajin Koroth homepage](https://web.uvic.ca/~skoroth/)
- [Zhenjian Lu homepage](https://luzhenjian.github.io/)
- [UVic CS Faculty](https://www.uvic.ca/ecs/computerscience/people/faculty/index.php)
- [Cockett: Abstract Computability](https://cspages.ucalgary.ca/~robin/talks/turing.pdf)
