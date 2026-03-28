# Researchers Working on Formalized Complexity/Computability Theory

## Saarland University — Programming Systems Lab (UdS-PSL)

The most productive group in this space. Based in Saarbrücken, Germany.
Primary proof assistant: **Coq**.

### Yannick Forster
- **Current affiliation:** INRIA, France (as of 2025; previously Saarland)
- **Focus:** Synthetic computability, L-calculus as computation model,
  certified extraction, time invariance thesis
- **Key papers:**
  - "Weak Call-by-Value Lambda Calculus as a Model of Computation in Coq" (ITP 2017)
  - "The Weak Call-By-Value λ-Calculus is Reasonable for Both Time and Space" (POPL 2020)
  - "A Mechanised Proof of the Time Invariance Thesis" (ITP 2021)
  - "A Certifying Extraction with Time Bounds from Coq to Call-By-Value Lambda Calculus" (ITP 2019)
  - "Synthetic Mathematics for the Mechanisation of Computability Theory and Logic" (CSL 2025, invited talk)
  - "Correct and Complete Type Checking and Certified Erasure for Coq, in Coq" (JACM 2025)
- **Venues:** POPL, ITP, CSL, LICS, FSCD, JACM, JAR
- **Website:** https://yforster.de/

### Gert Smolka
- **Affiliation:** Saarland University (professor, now retired/emeritus)
- **Focus:** Constructive type theory, regular languages, two-way automata,
  computability theory
- **Key papers:**
  - "Regular Language Representations in the Constructive Type Theory of Coq" (JAR 2018)
  - "Two-Way Automata in Coq" (2016)
  - "Weak Call-by-Value Lambda Calculus as a Model of Computation in Coq" (ITP 2017)
- **Venues:** ITP, JAR, CPP

### Fabian Kunze
- **Affiliation:** Saarland University (initiated the complexity library)
- **Focus:** Complexity theory formalization, Cook-Levin, certified extraction,
  Turing machine programming
- **Key papers:**
  - "Mechanising Complexity Theory: The Cook-Levin Theorem in Coq" (ITP 2021)
  - "The Weak Call-By-Value λ-Calculus is Reasonable for Both Time and Space" (POPL 2020)
  - Verified λ-calculus abstract machines (APLAS 2018)
- **Venues:** ITP, POPL, APLAS

### Lennard Gäher
- **Affiliation:** Saarland University (then MPI-SWS)
- **Focus:** Cook-Levin theorem mechanization, covering cards technique
- **Key papers:**
  - "Mechanising Complexity Theory: The Cook-Levin Theorem in Coq" (ITP 2021)
  - Bachelor thesis: "Towards a Formal Proof of the Cook-Levin Theorem"
- **Venues:** ITP

### Christian Doczkal
- **Affiliation:** Saarland University → INRIA
- **Focus:** Regular languages, finite automata, Myhill-Nerode theorem,
  two-way automata, WS1S
- **Key papers:**
  - "Regular Language Representations in the Constructive Type Theory of Coq" (JAR 2018)
  - "Two-Way Automata in Coq" (2016)
  - "Completeness and Decidability Results for CTL in Coq" (2014)
- **Venues:** JAR, ITP, CPP

### Dominik Kirst
- **Affiliation:** Saarland University
- **Focus:** Synthetic undecidability, first-order logic, computability
- **Key papers:**
  - Synthetic undecidability results in Coq
  - Formalization of first-order logic
- **Venues:** ITP, CPP, LICS

### Maximilian Wuttke
- **Affiliation:** Saarland University
- **Focus:** Turing machine verification, time invariance
- **Key papers:**
  - "A Mechanised Proof of the Time Invariance Thesis" (ITP 2021)
- **Venues:** ITP

---

## Carnegie Mellon / Lean Community

### Mario Carneiro
- **Affiliation:** Carnegie Mellon University (PhD student under Jeremy Avigad)
- **Focus:** Mathlib computability, Turing machines, partial recursive functions,
  Lean metatheory
- **Key papers:**
  - "Formalizing Computability Theory via Partial Recursive Functions" (ITP 2019)
  - "Lean4Lean: Formalizing the metatheory of Lean"
- **Proof assistant:** Lean (Mathlib)
- **Venues:** ITP, CPP
- **Notable:** Built all of Mathlib's `Computability.*` module, including TM0/TM1/TM2

---

## University of Bologna — Matita Group

### Andrea Asperti
- **Affiliation:** University of Bologna, Italy (Full Professor)
- **Focus:** Turing machines in Matita, universal TM, speedup theorem,
  multi-tape TMs, "Reverse Complexity" program
- **Key papers:**
  - "Formalizing Turing Machines" (ITP 2012)
  - "A formalization of multi-tape Turing machines" (TCS 2015)
  - "The Speedup Theorem in a Primitive Recursive Framework" (CPP)
- **Proof assistant:** Matita
- **Venues:** ITP, TCS, CPP
- **Notable:** Proposed TM formalization as a benchmark for comparing proof assistants

### Wilmer Ricciotti
- **Affiliation:** University of Bologna → University of Edinburgh
- **Focus:** Co-author of TM formalizations in Matita
- **Key papers:**
  - "Formalizing Turing Machines" (ITP 2012)
  - "A formalization of multi-tape Turing machines" (TCS 2015)
- **Proof assistant:** Matita
- **Venues:** ITP, TCS

---

## Isabelle/HOL Community

### Jian Xu
- **Affiliation:** (University affiliation at time of publication)
- **Focus:** Universal Turing machine, computability theory in Isabelle
- **Key papers:**
  - "Mechanising Turing Machines and Computability Theory in Isabelle/HOL" (ITP 2013)
- **Proof assistant:** Isabelle/HOL
- **Venues:** ITP

### Xingyuan Zhang
- **Affiliation:** (Co-author with Xu)
- **Focus:** Turing machines, computability in Isabelle
- **Key papers:**
  - "Mechanising Turing Machines and Computability Theory in Isabelle/HOL" (ITP 2013)
- **Proof assistant:** Isabelle/HOL

### Christian Urban
- **Affiliation:** King's College London
- **Focus:** Turing machines, nominal logic, formalization
- **Key papers:**
  - "Mechanising Turing Machines and Computability Theory in Isabelle/HOL" (ITP 2013)
- **Proof assistant:** Isabelle/HOL
- **Venues:** ITP, CPP

### Frank J. Balbach
- **Affiliation:** (Independent researcher / AFP contributor)
- **Focus:** Cook-Levin theorem in Isabelle/HOL
- **Key papers:**
  - "The Cook-Levin theorem" (AFP, January 2023, updated 2026)
- **Proof assistant:** Isabelle/HOL
- **Venues:** AFP (Archive of Formal Proofs)
- **Notable:** First Cook-Levin formalization in Isabelle; follows Arora & Barak textbook

### Tobias Nipkow
- **Affiliation:** TU Munich (Professor)
- **Focus:** Regular expressions, verified lexical analysis, Isabelle/HOL development
- **Key papers:**
  - Verified lexical analyzer with polymorphic automata
  - Various Isabelle/HOL foundations
- **Proof assistant:** Isabelle/HOL
- **Venues:** ITP, JAR, JFP

### Lawrence Paulson
- **Affiliation:** University of Cambridge (Professor)
- **Focus:** Finite automata via hereditarily finite sets, Isabelle foundations
- **Key papers:**
  - "A Formalisation of Finite Automata using Hereditarily Finite Sets"
- **Proof assistant:** Isabelle/HOL
- **Venues:** ITP, JAR

---

## CSLib Project (Lean 4)

### Project Team
- **Affiliation:** Lean FRO (Focused Research Organization) / leanprover org
- **Focus:** Building a comprehensive CS library for Lean 4, including
  complexity theory
- **Key papers:**
  - "CSLib: The Lean Computer Science Library" (arXiv:2602.04846, 2026)
  - "Computer Science as Infrastructure" (arXiv:2602.15078, 2026)
- **Proof assistant:** Lean 4
- **Website:** https://www.cslib.io/

---

## LeanDojo / Millennium Prize Problems

### Project Team
- **Affiliation:** Various (open-source project)
- **Focus:** Formal statements of Millennium Prize Problems in Lean 4,
  including P vs NP
- **Proof assistant:** Lean 4
- **Repo:** https://github.com/lean-dojo/LeanMillenniumPrizeProblems

---

## Coq Regular Languages Community

### Karl Palmskog
- **Affiliation:** KTH Royal Institute of Technology, Sweden
- **Focus:** Maintaining coq-reglang (Doczkal-Smolka regular language library)
- **Proof assistant:** Coq
- **Repo:** https://github.com/palmskog/coq-reglang

### Simão Melo de Sousa (RGCoq)
- **Affiliation:** University of Beira Interior, Portugal
- **Focus:** Regular grammars and finite automata in Coq
- **Repo:** https://github.com/simasgrilo/RGCoq

---

## Nuprl (Historical)

### Robert Constable
- **Affiliation:** Cornell University (Professor)
- **Focus:** Automata theory including Myhill-Nerode theorem in Nuprl
- **Proof assistant:** Nuprl
- **Notable:** One of the earliest automata theory formalizations

---

## Key Venues

| Venue | Full Name | Type | Relevance |
|-------|-----------|------|-----------|
| **ITP** | Interactive Theorem Proving | Conference | Primary venue for formalization papers |
| **CPP** | Certified Programs and Proofs | Conference | Co-located with POPL |
| **POPL** | Principles of Programming Languages | Conference | For foundational PL/computability results |
| **LICS** | Logic in Computer Science | Conference | Logical foundations |
| **CSL** | Computer Science Logic | Conference | Constructive/synthetic methods |
| **FSCD** | Formal Structures for Computation and Deduction | Conference | Rewriting, lambda calculus |
| **APLAS** | Asian Symposium on PL and Systems | Conference | Verification of abstract machines |
| **JAR** | Journal of Automated Reasoning | Journal | Extended formalization papers |
| **JACM** | Journal of the ACM | Journal | Top CS journal |
| **TCS** | Theoretical Computer Science | Journal | Elsevier journal for TCS |
| **AFP** | Archive of Formal Proofs | Repository | Isabelle formalizations (peer-reviewed) |
| **LMCS** | Logical Methods in Computer Science | Journal | Open-access logic/CS journal |
| **JFP** | Journal of Functional Programming | Journal | FP-related formalizations |

---

## Summary by Proof Assistant

| Proof Assistant | Active Researchers | Primary Affiliation |
|-----------------|-------------------|---------------------|
| **Coq/Rocq** | Forster, Kunze, Gäher, Smolka, Doczkal, Kirst, Wuttke | Saarland → INRIA |
| **Lean** | Carneiro, CSLib team, LeanDojo team | CMU, Lean FRO |
| **Isabelle/HOL** | Xu, Zhang, Urban, Balbach, Nipkow, Paulson | KCL, TU Munich, Cambridge |
| **Matita** | Asperti, Ricciotti | Bologna |
| **Nuprl** | Constable | Cornell |
