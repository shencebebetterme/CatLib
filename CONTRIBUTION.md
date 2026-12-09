# Contributing mathematics to CatLib

A contribution should serve two readers. Someone studying the source should be able to find its numbered result and follow the argument. Someone working on a new problem should be able to import the result by subject and apply it from its Lean statement. This workflow applies to a new proof from a printed text, a port from another Lean library, and a refactor that brings several sources together.

## 1. Decide what to integrate

Start with one result or a group of results that share a construction or proof. Record the source edition or revision, section and theorem number, hypotheses, and conclusion. For existing Lean code, also record the repository, commit, module and declaration. Search Mathlib and CatLib by mathematical concept, statement and equivalent formulations. Two declarations with different names may already prove the same thing.

| What the comparison shows | Contribution to make |
| --- | --- |
| An existing declaration proves the source statement directly | Point the reader to it. Add a short corollary if the source formulation needs a change of notation or hypotheses. |
| Several proofs use the same argument | Prove the common theorem under the hypotheses the argument uses. Derive the source versions and migrate existing callers that benefit. |
| The source supplies a new construction or theorem | Implement it in the appropriate subject module and expose the properties a downstream proof needs. |
| The proof covers a special case or assumes an open result | State the restriction or assumption explicitly. Record the remaining claim with its proof status in the reader or coverage notes. |

For a port, inspect the proof dependencies as well as the statement. Pin the upstream reference and preserve the applicable license and attribution when adapting code. For tables or generated coefficients, identify the versioned data and its label order. Use the repository's pinned toolchain and dependencies. Explain any proposed dependency change separately. See the [upstream comparison](docs/upstream-coverage.md) and an [attributed proof adapted to CatLib](CatLib/Models/TambaraYamagami/Pentagon.lean).

## 2. Reserve CatLib for mathematics with independent use

Start a book or paper formalization in `books/` or `papers/`, following the author's notation, numbering, and argument. Move a result into `CatLib/` when you can state what another development could use it for, in mathematical terms independent of that source. Put the canonical declaration in the relevant subject module and have the reader import and specialize it.

- **A general argument can come from a special case.** In a proof about rank-two subrings, the determinant argument shows that an integer matrix of any odd size satisfying $A^2 = I + nA$ with $n$ natural must have $n=0$. State that lemma once so it applies in every odd rank. [Odd-rank obstruction](CatLib/FusionRing/RankTwo/OddRank.lean)
- **A fixed rank can itself be a natural hypothesis.** The classification of the possible Grothendieck rings of *every* complex rank-two fusion category is a reusable theorem. The pointed and Fibonacci models are also useful inputs to other constructions. Keep their definitions and properties importable independently of the classification proof. [Rank-two classification](CatLib/Classification/RankTwo/MainTheorem.lean) · [Rank-two realizations](CatLib/Models/RankTwo/Realizations.lean)
- **A step needed only for one source belongs with its proof.** Keep a paper's candidate enumeration, elimination of particular rows, and assembly of numbered conclusions in `papers/`. Likewise, keep a book's worked examples and one-off specializations in `books/`. If a case calculation reveals a criterion that applies beyond that calculation, extract the criterion into `CatLib/` and leave its application in the reader. [Rank-four candidate search](papers/Rank4/FixedInvolutionSearch.lean) · [Rank-four reader](papers/RankFour.lean)
