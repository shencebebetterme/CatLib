# Phase 9 — Topological quantum field theory

**Objective.** Connect the categorical infrastructure to mathematical physics.

## Implementation targets

Each target links to its proof obligations. The CatLib declarations listed below are starting points. Mark a target complete when a standalone client can use the stated result.

- [ ] Graphical calculus and coherence for ribbon categories — [9A](#9a--ribbon-diagrams-and-link-evaluation) and [D1](#d1-framed-isotopy-and-ribbon-coherence).
- [ ] Reshetikhin–Turaev (RT) invariants of colored framed links — [A4–A5](#a4-reshetikhinturaev-evaluation) and [D1](#d1-framed-isotopy-and-ribbon-coherence).
- [ ] Kirby calculus and invariance under changes of surgery presentation — [A6](#a6-kirby-color-and-algebraic-surgery-moves) and [D2](#d2-kirby-calculus-and-surgery-presentations).
- [ ] RT invariants of closed oriented 3-manifolds — [D3](#d3-the-rt-invariant-of-a-closed-3-manifold).
- [ ] Turaev–Viro (TV) state sums for spherical fusion categories — [C0–C5](#9c--turaevviro-state-sums).
- [ ] Pachner move invariance and independence of triangulation — [C6–C8](#c6-orthogonality-and-the-local-2--3-identity) and [D5](#d5-triangulations-and-pachner-connectivity).
- [ ] Turaev–Viro–Reshetikhin–Turaev equivalence on closed oriented 3-manifolds, `TV_C(M) = RT_{Z(C)}(M)` — [9E](#9e--comparison-of-tv-and-rt).
- [ ] Construction of modular functors from modular tensor categories — [9B](#9b--algebraic-modular-functors) and [D4](#d4-modular-functors-on-surfaces).
- [ ] Mapping class group representations for surfaces of arbitrary genus — [B4–B6](#b4-markings-and-elementary-operators) and [D4](#d4-modular-functors-on-surfaces).
- [ ] TQFTs with boundaries and topological defects — [C9](#c9-boundary-spaces-and-sewing), [D6](#d6-the-tv-bordism-functor) and [9F](#9f--boundaries-and-topological-defects).

## Implementation order

**Work down the file for a sequential implementation.** For the shortest route to the state sum, finish 0, A1–A2 and S1, then proceed directly to C0.1. The ribbon and higher-genus proofs do not block 9C.

```text
0  Conventions and reusable API inventory
└─ A1–A2  Tensor words, duality and planar evaluation
   ├─ A3–A4  Ribbon presentation → evaluation functor
   └─ S1  Semisimple factorization and perfect pairings
      ├─ A5–A6  Link calculations and Kirby identities (use A3–A4)
      ├─ B1–B3  Handle blocks → sewing → dimensions (modular input for Verlinde)
      │  └─ B4–B6  Markings and operators → relations → modular functor (use A3–A5)
      └─ C3–C4  Face spaces → tetrahedral tensors (use C0.1–C0.2)
C0.1–C0.2  Tensor contractions and finite sums ─┐
C1–C2      Oriented complexes and patches ─────┼─ C5  Relative and closed sums
C3–C4      Normalized tetrahedral tensors ─────┘
C3–C5 → C6  Orthogonality and 2 ↔ 3 → C7  1 ↔ 4
C5 + C6 + C7 → C8  Global invariance → C9  Boundary sewing
C10  Regression examples alongside C0–C9

A3–A5 → D1  Framed links ─┐
A6 + D2  Kirby calculus ───┴─ D3  RT on closed 3-manifolds
B4–B6 → D4  Geometric modular functor and mapping class group actions
C8 + D5  Pachner connectivity → TV on closed 3-manifolds
C9 + D5 → D6  TV bordism functor
D3 + D6 + modularity of Z(C) → 9E  TV–RT comparison
D6 + module and bimodule categories → 9F  Boundaries and defects
```

### 0. Conventions, scope and reuse

- [ ] Read [principles.md](principles.md). For each proposed result, search for existing declarations, write the precise statement and list its dependencies before choosing proof coordinates.
- [ ] Keep the current category, monoidal, duality, pivotal, ribbon and fusion hierarchy. Use explicit structure arguments when comparing choices. Check inherited instances on the same carrier.
- [ ] Start 9A in a general ribbon category. A closed diagram takes values in `End(𝟙_ C)`. Pass to a scalar only after specifying an identification with the base field.
- [ ] For 9B target modular fusion categories over `ℂ` first. For 9C target spherical fusion categories over an algebraically closed field `k` of characteristic zero. Keep the linear algebra and local identities general whenever their proofs permit.
- [ ] Fix representatives `Xᵢ` of `SimpleClass C`, the dual-label involution, comparison isomorphisms and the unit label `0`. Prove invariance under replacing representatives and reindexing.
- [ ] Write `dᵢ = dim(Xᵢ)`, `K = ∑ᵢ dᵢ²` and, only where needed, choose `D` with `D² = K`. Use spherical dimensions throughout TV. Record every place where division requires nonvanishing.
- [ ] Fix positive crossing, positive framing, composition direction, orientation of an ordered simplex and order of tensor factors. Add tests for the positive Hopf link, its orientation reversal and one twist before using any matrix formula.
- [ ] Extend the existing mathematical modules where appropriate. Keep topology-specific constructions in `CatLib/TQFT/`. Put general finite tensor contractions and simplicial lemmas in reusable modules whose imports do not depend on TQFT.

### Existing entry points

| Need | Start here | Check before extending |
| --- | --- | --- |
| Coherence and evaluation | Mathlib `CategoryTheory.Monoidal.Free.Coherence`, `CategoryTheory.Monoidal.Braided.Basic`, [pivotal and ribbon reader](results/Foundations/PivotalAndRibbon.lean) | Reuse monoidal coherence, Yang–Baxter, cyclicity and duality of traces. |
| Fusion coordinates | [Fusion spaces](results/Models/FusionSpaces.lean), [matrix pentagon](CatLib/FusionCategory/FusionMultiplicity/Associator.lean), [inverse matrices](CatLib/FusionCategory/FusionMultiplicity/Symbols.lean), [basis changes](CatLib/FusionCategory/Deformation/AssociatorBlocks.lean) | The recoupling API includes arbitrary multiplicities. Identify its coordinates with the actual Hom spaces used below. |
| Dimensions | [Simple dimensions](CatLib/TensorCategory/Pivotal/SimpleDimension.lean), [pivotal dimensions](CatLib/TensorCategory/Pivotal/PivotalDimension.lean), [global dimension](CatLib/FusionCategory/Dimension/GlobalDimension.lean) | Use `FusionCenter.categoricalDimOfIso_ne_zero` after identifying the spherical sum with the categorical dimension. |
| Handles, modular matrices and actions | [Handle object](CatLib/Modular/HopfLink.lean), [modular data](results/Modular/ModularData.lean), [genus-one representations](results/Modular/IndicatorsAndCongruence.lean) | CatLib uses the positive Hopf matrix and inverse twist for its modular generators. The BK matrix reverses one color. |
| Surface calculations | [Surface blocks](CatLib/ModularFunctor/SurfaceBlocks.lean), [surgery scalars](CatLib/ModularFunctor/SurfaceInvariants.lean), [BK reader](books/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors/Reading/Chapter05.lean) | `sewing_finrank` takes the sewing map as an input. `surgeryScalar` takes a link evaluation and correction exponent as inputs. Construct these inputs. |
| Finite tensors and simplices | Mathlib `LinearAlgebra.PiTensorProduct.Basic`, `LinearAlgebra.Contraction`, `AlgebraicTopology.SimplicialComplex.Basic` | Reuse `PiTensorProduct.reindex`, `tmulEquiv`, `contractLeft`, `contractRight` and the abstract simplicial complex API. |

## 9A — Ribbon diagrams and link evaluation

Import [CatLib.TQFT](CatLib/TQFT.lean) or browse the [ribbon diagrams reader](results/TQFT/RibbonDiagrams.lean).
Composition `f ≫ g` applies `f` first. Positive crossings use `(β_ X Y).hom`, and a positive curl contributes `θ`.
The presentation has formal signed boundaries and local moves. The geometric comparison belongs to [D1](#d1-framed-isotopy-and-ribbon-coherence).

### A1. Tensor words, signs and duality

- [x] Define typed signed words, empty word, concatenation and reversal with dualization. Keep a fixed bracketing for evaluation in a non-strict monoidal category.
- [x] Construct the comparison maps for concatenation, the empty word and the dual of a word. Prove their unit, associativity and double-dual compatibility diagrams.
- [x] Establish whiskering, interchange and substitution of coupons with ordered inputs and outputs. Make transport across word equalities explicit in the public lemmas.
- [x] Prove the two snake identities, mate identities, sliding past a cup or cap and cyclic rotation of invariant tensors with heterogeneous labels. Compare with [existing rotation lemmas](CatLib/FusionCategory/Indicators/HigherRotationPeriod.lean).

**Client test.** Rebracket a four-letter word by two paths. Rotate a three-legged invariant tensor a full turn and recover the original morphism.

### A2. Planar and spherical evaluation

- [x] Define planar expressions generated by identities, composition, tensor, evaluation, coevaluation and coupons. Give each expression a source, target and interpretation as a morphism.
- [x] Derive invariance under the planar relations from the axioms of a pivotal category. Prove compatibility with substitution into an arbitrary surrounding diagram.
- [x] Construct left and right closures and partial traces. Prove iterated closure, cyclicity, dinaturality and compatibility with tensor products.
- [x] For a spherical category prove equality of evaluations across a change of the exterior region, using the equality of left and right traces. State precisely which combinatorial changes of cut are covered.
- [x] Keep this part independent of braidings. A permutation of vector-space factors in a contraction must never permute strands in a general spherical category.

**Client test.** Evaluate a loop and a closed two-coupon diagram by both cuts. Use a spherical category with no braiding assumption.

### S1. Shared semisimple factorization for 9A, 9B and 9C

Complete this step before the simple-channel calculations in A5. It uses 0 and the relevant duality lemmas from A1–A2.

- [x] For a split finite semisimple category prove that composition induces a natural linear equivalence
  `⨁ᵢ Hom(X,Xᵢ) ⊗ₖ Hom(Xᵢ,Y) ≃ₗ[k] Hom(X,Y)`.
  Give the inverse by decomposing the identity of `X` and prove that the resulting map is independent of the decomposition.
- [x] Construct inclusion and projection families for every simple summand. Prove the matrix-unit equations and `∑ᵢ,ₐ ιᵢₐ ∘ πᵢₐ = 𝟙`. Keep the multiplicity index `a` throughout.
- [x] For spherical fusion categories prove that `Hom(X,Y) × Hom(Y,X) → k`, given by `tr(g ∘ f)`, is a perfect pairing. Compute its inverse tensor using the factor `dᵢ⁻¹` on a simple block.
- [x] Use rigidity to derive the two-factor sewing map
  `⨁ᵢ Hom(𝟙, A ⊗ Xᵢᘁ) ⊗ₖ Hom(𝟙, Xᵢ ⊗ B) ≃ₗ[k] Hom(𝟙, A ⊗ B)`
  with the evaluation `Xᵢᘁ ⊗ Xᵢ ⟶ 𝟙`. Check the dual convention against Mathlib. Prove naturality in both objects.

**Client test.** Apply both inverse maps to a morphism through a summand of multiplicity two. Test zero Hom spaces as well as simple ones.

### A3. Presented ribbon category

- [x] Add positive and negative crossings, twists of either sign and oriented dual strands. Specify which generator changes framing by one.
- [x] Define the relations independently of evaluations. Include inverse cancellation, distant interchange, braid relations, naturality at coupons, compatibility with bends, balancing and the ribbon dual-twist law.
- [x] Treat a curl by its framing correction. Deleting an arbitrary curl without compensation would lose framed-link information.
- [x] Show that the generated equivalence is a congruence for composition, tensor and duality. Construct the quotient category and its ribbon structure.
- [x] Prove the [universal property](CatLib/TQFT/FreeRibbon.lean) for a typed signature. `RibbonTangle.evaluate` extends every assignment of colors and coupons. Isomorphisms on positive colors extend uniquely when the original coupon squares commute. The comparison on negative letters is forced by duality.

**Client test.** Construct both sides of the colored three-strand braid relation and the two orientations of a curl in the quotient.

### A4. Reshetikhin–Turaev evaluation

- [x] Interpret every ribbon generator in the target. Prove each relation using the target axioms and lift the interpretation to the quotient.
- [x] Package the result as a strong monoidal braided functor preserving duals and twist. Prove agreement with A2 on planar diagrams.
- [x] Define [closed diagrams without coupons](CatLib/TQFT/LinkInvariant.lean). Prove multiplicativity under split union, cyclic recutting, changing the side of a cut and reversing a whole closed block by its mate.
- [x] Prove [orientation reversal with dual color](CatLib/TQFT/LinkOrientation.lean). Use one label per component to select individual components. Reversal acts on every occurrence of each selected label, and reversing twice gives the original class.
- [x] Prove [naturality](CatLib/TQFT/LinkNaturality.lean) under strong braided functors preserving the twist, including ribbon equivalences. The unit comparison transports `End(𝟙)`. Isomorphic colorings give equal evaluations.

**Client test.** Apply the same functor to two related link diagrams and prove equality for arbitrary valid colors. Track their framing explicitly.

### A5. Scalar evaluations and conventions

- [x] Evaluate the empty link, the zero-framed unknot, a simple unknot with framing `m : ℤ` and the Hopf link. Obtain `1`, `dᵢ`, `θᵢᵐ dᵢ` and the categorical Hopf entry for the chosen positive convention.
- [x] Identify the matrix after reversal of one component with `hopfLinkMatrix`.
- [x] Check the [torus normalization](CatLib/TQFT/TorusConvention.lean) against the existing genus-one action. The projective representatives use the positive Hopf matrix and the inverse twist. The center's linear action divides the Hopf matrix by the dimension of the input category.
- [x] Derive fusion of parallel strands, the projector onto a simple summand and the trace of a closed braid. Test a nontrivial braid closure in a concrete category.

**Client test.** Compute a linked pair from the diagram and independently from `RibbonStructure.sMatrix`. Include a color with a distinct dual. [ConcreteRibbon](Tests/ConcreteRibbon.lean) checks the Fibonacci value `−1` for `τ, τ` and the character of `ℤ/3` with `X ≇ Xᘁ`.

### A6. Kirby color and algebraic surgery moves

- [x] Extend evaluation multilinearly in component colors. Define `Ω = ∑ᵢ dᵢ [Xᵢ]` as a formal weighted color, allowing dimensions that are not natural numbers.
- [x] Prove the fusion eigenvector identity for `Ω`. In the modular case derive the encircling projector onto the tensor-unit sector.
- [x] Prove the [local slide identity](CatLib/TQFT/KirbySlide.lean) for a cut described by a natural family `b_X : X ⊗ V ⟶ X ⊗ V`. The weighted closure of `b_(X ⊗ U)` leaves `𝟙 U` beside the original closure. The proof uses the full simple-channel resolution and works for `Uᘁ` and linear exterior operations.
- [ ] Derive that natural family and the exterior operation from an arbitrary marked diagram. Show that bending, cabling and regluing it implements the diagrammatic handle slide in each orientation.
- [x] Evaluate isolated `±1`-framed Kirby unknots as `p± = ∑ᵢ θᵢ^(±1) dᵢ²`. Establish `p+ p− = K` and determine the precise correction units for the chosen signature convention.
- [x] Compute the signature of an integral linking matrix, including singular cases, and its change under matrix slides and signed stabilizations. For `a = D / p+`, prove `D⁻¹ p+ a = D⁻¹ p− a⁻¹ = 1` using `D² = K`. [KirbyEvaluation](CatLib/TQFT/KirbyEvaluation.lean) evaluates the split component in the diagram sum and proves both normalized stabilization laws.
- [ ] Extract the linking matrix from the diagram, prove that diagram moves induce the stated matrix operations, and combine the handle-slide identity with `surgeryScalar`. The [matrix slide theorem](CatLib/TQFT/LinkingSurgery.lean) keeps the supplied link value fixed.

**Client test.** Compare the empty surgery diagram with both signed stabilizations and check a slide involving linked components. Leave classification of geometric surgery presentations to 9D.

## 9B — Algebraic modular functors

The [surface states reader](results/TQFT/SurfaceStates.lean) collects the constructions below. The two sewing maps and the handle spectrum give independent proofs of block dimension identities. The [Verlinde client](Tests/Verlinde.lean) compares both cuts at genus two. The [signed client](Tests/MarkedBlocks.lean) recovers the three-point formula with a dualized incoming label.

### B1. Handle object and marked surface blocks

- [x] Specialize the existing `handleObject` to `H = ⨁ᵢ Xᵢ ⊗ Xᵢᘁ`. Construct its injections and projections and prove covariance under changes of representative and enumeration.
- [x] Use `ModularFunctor.surfaceBlock` to construct the finite-dimensional space
  `V(g,L) = Hom(𝟙, H^⊗g ⊗ X₁ ⊗ ⋯ ⊗ Xₙ)`
  with the actual bracketing used by the library. Make the action of label morphisms explicit.
- [x] Interpret an ordered list of signed boundary colors using their actual representatives and right duals in [MarkedBlocks](CatLib/TQFT/MarkedBlocks.lean).
- [ ] Organize marked circles into cyclic orders and disconnected surfaces. Assign `k` to the empty surface and tensor products to disjoint unions.
- [x] Compute the vacuum sphere, disk, two-point sphere, pair of pants and unpunctured torus. Identify the torus basis using actual coevaluations with their normalization.

**Client test.** Realize `V(1,[]) ≃ₗ[k] (SimpleClass C → k)` and identify the annulus with the corresponding Hom space.

**Pointed example.** [PointedBlocks](CatLib/TQFT/PointedBlocks.lean) uses invertibility of the coevaluation to identify the ordered block with functions from tuples of simple labels to the genus-zero block, even without a braiding. The [graded client](Tests/PointedBlocks.lean) tests the ordered charge constraint for cocycle-twisted graded vector spaces.

### B2. Construct the sewing maps

- [x] For a separating seam, specialize S1 to the two blocks, with the required rebracketings and explicit braid paths. Construct the linear inverse.
- [x] For a nonseparating seam, distribute Hom and tensor over the handle biproduct to prove
  `⨁ᵢ V(g,L ++ [Xᵢ,Xᵢᘁ]) ≃ₗ[k] V(g+1,L)`
  with the prescribed movement of the handle to its standard position.
- [x] Prove [vacuum insertion and propagation](CatLib/TQFT/Vacuum.lean) at any specified position in the boundary list.
- [ ] Prove compatibility with orientation reversal, naturality in the remaining labels and compatibility with disjoint union.
- [ ] Prove that independently sewing two disjoint seams commutes after the canonical reindexing. Compare successive separating and nonseparating sewings on a common cut system.
- [ ] Construct the duality pairing for opposite orientations. State whether the comparison uses the reverse ribbon category. Prove nondegeneracy and the sewing law for this pairing.

**Client test.** Supply the constructed maps to `sewing_finrank` and check a four-point sphere and a one-handle self-sewing. The client should take no sewing equivalence as a hypothesis.

### B3. Fusion trees and generalized Verlinde formula

- [x] Build the direct sum over internal simple labels of tensor products of trivalent Hom spaces for a chosen fusion tree. Construct its equivalence with the categorical block by iterated sewing.
- [x] Identify changes of tree and adjacent exchanges with the actual F- and R-maps. Prove their matrix formulas with all fusion multiplicities.
- [x] Derive dimension recurrences for separating and nonseparating sewings. Identify the handle operator on the fusion ring with multiplication by `∑ᵢ [Xᵢ][Xᵢᘁ]`.
- [x] In the modular case diagonalize this operator with the categorical S-matrix. For `s = S / D` and outgoing simple labels prove
  `dim V(g;i₁,…,iₙ) = ∑ⱼ s₀ⱼ^(2−2g−n) ∏ₐ sᵢₐⱼ`.
  Cast the finite dimension into the coefficient field, use integer exponents and prove `s₀ⱼ ≠ 0`. Dualize incoming labels.

**Client test.** Recover the fusion coefficient on a three-point sphere with the output dualized, the rank on the torus and agreement of both sewing recurrences at genus two.

The [fusion tree client](Tests/FusionTree.lean) uses the [complete cut system](CatLib/TQFT/CutSystem.lean) and [tree realization](CatLib/TQFT/TreeBlocks.lean) in a fixed cut order. [TreeMoves](CatLib/TQFT/TreeMoves.lean) identifies local changes with the [multiplicity-resolved matrices](CatLib/TQFT/FusionMoves.lean). Coherence here concerns trees with a fixed order of leaves. The relations for moving between different cut systems remain in B4–B5.

### B4. Markings and elementary operators

- [ ] Define a combinatorial marking by oriented pieces, ordered flags, paired seams, distinguished boundary flags and external labels. Check genus and boundary bookkeeping under cutting and gluing.
- [ ] Present a groupoid with explicit generators, inverses, source and target checks, and relations from a fixed version of the [Bakalov–Kirillov moves](https://arxiv.org/abs/math/9809057). Include combinatorial isomorphisms identifying endpoint markings and their compatibility with moves. Record the translation from the chosen presentation to the BK reader.
- [ ] Construct the `Z` rotation, `B` exchange, `F` fusion and inverse cutting maps, including block braids and unit moves. Distinguish removal of a cut from an F-matrix change of tree.
- [ ] Construct the one-holed torus `S` operator **with an arbitrary boundary label** and its inverse using the handle and ribbon calculus. Derive boundary twists. Recover CatLib's matrices when the boundary label is the unit.

**Client test.** Compute operators on a four-point sphere and a punctured torus. Verify that the unit-boundary specialization agrees with the existing [projective torus action](results/Modular/IndicatorsAndCongruence.lean).

### B5. Relations and anomaly

- [ ] Prove the genus-zero relations MF1–MF7 for the chosen operators. Include cyclicity, symmetry of fusion, associativity, disjoint supports, cylinder attachment, block braids and the annulus twist. Derive the pentagon and hexagon comparisons in fusion coordinates.
- [ ] Check the one-holed torus relations, including the boundary twist in the fourth power of `S`. Prove the mixed relation on the two-holed torus (MF9). Track the exact scalar for every relation before passing to projective classes.
- [ ] Prove compatibility with relabeling, disjoint union and both kinds of sewing. Verify that all maps preserve the required pairings up to the declared anomaly.
- [ ] Choose a treatment of the anomaly. Construct projective maps and their scalar cocycle, then the corresponding central extension and linear action. If using integer weights, construct their cocycle and prove its cocycle law and normalization.
- [ ] Compare the resulting genus-one generators with `ribbonProjectiveRepresentation`. For a spherical Drinfeld center use `centerGaussSum_eq_dimension` to identify the anomaly-free normalization and compare with `centerModularRepresentation`.

**Client test.** Check a nontrivial mixed relation as a map on blocks. Test the scalar correction in a modular example and its cancellation in a center. Treat zero-dimensional blocks without requiring a preferred nonzero vector.

### B6. Assemble the algebraic modular functor

- [ ] Descend the generator action to paths modulo the proved relations. Construct the actual functor on the presented groupoid with its coherent disjoint-union and sewing isomorphisms.
- [ ] For every genus give the projective representation of the automorphism group of a marked object and the linear representation of the chosen extension. Prove change-of-marking conjugacy for markings connected by a path.
- [ ] Distinguish paths changing a decomposition on a fixed surface from automorphisms of a marked surface. Specify the relabelings or endpoint identifications representing mapping classes. Do not identify loops in a simply connected marking complex with the mapping class group.
- [ ] State the separate geometric comparison obligations for 9D. They include existence and connectedness of markings, completeness of the move relations and identification of automorphisms with isotopy classes of homeomorphisms. Record the precise transport theorem that will use this comparison.

**Client test.** Act on a genus-two block using two related words, compare their projective actions and check sewing equivariance. The algebraic result must be usable without a geometric presentation theorem.

## 9C — Turaev–Viro state sums

**Scope.** Start with finite, ordered, oriented simplicial complexes assembled from tetrahedra, including patches with boundary. Prove independence of the auxiliary order. Use a spherical fusion category with arbitrary fusion multiplicities. No braiding, unitarity, positivity, self-duality of simples or preferred bases are required. The algebraic model follows [Barrett–Westbury, §§2–5](https://arxiv.org/pdf/hep-th/9311155).

### C0.1. Finite tensor contractions

- [ ] For a finite type of ports with finite-dimensional spaces `Eₚ`, implement canonical reindexing, splitting over disjoint unions and the empty tensor product. Prove the coherence identities on pure tensors using Mathlib's `PiTensorProduct`.
- [ ] Define a pairing of ports by a fixed-point-free involution on the internal ports, with compatible perfect pairings. External ports stay unpaired. Support multiple edges and self-contractions.
- [ ] Define simultaneous contraction to the tensor product of the external spaces. Prove its pure-tensor formula, linearity, invariance under renaming ports and independence of the order of contracting disjoint pairs.
- [ ] Identify the coevaluation tensor with the identity endomorphism. Show that summation over a basis and its dual computes contraction independently of the chosen basis. Identify a contracted output and input with an ordinary partial trace.
- [ ] Prove associativity of gluing and compatibility with disjoint union. Derive **local replacement** by proving that two patches with equal tensors under a specified boundary identification give equal tensors after gluing to the same exterior.

**Client test.** Contract a cycle of three linear maps in two orders and recover the trace of the composite. Glue two open networks with permuted external indices. Include an empty boundary and a zero-dimensional factor.

### C0.2. Finite label sums and weighted gluing

- [ ] Model assignments on a finite set, restriction to a subset, extension by compatible assignments and transport by relabeling. Include dependent choices, such as face-basis slots depending on edge labels.
- [ ] Prove that assignments on a union are equivalent to pairs of assignments agreeing on the intersection. Give a finite sum formula grouped first by interface assignment, then by the two independent interior assignments.
- [ ] Show that finite sums commute with linear contraction. Prove product splitting for weights on vertices and edges when each interface contribution is counted once.
- [ ] Build a weighted version of local replacement quantified over **every fixed boundary coloring**. Keep tensor equality in a single boundary space for each coloring. Use a direct sum to combine different boundary spaces.

**Client test.** Verify the gluing identity with a shared weighted edge and a boundary coloring with no admissible extension. Its contribution must be zero.

### C1. Oriented finite complexes and patches

- [ ] Use Mathlib's `PreAbstractSimplicialComplex` or `AbstractSimplicialComplex` with finite support. Decide how to represent the empty simplex in joins and links. Mathlib's face sets contain nonempty simplices.
- [ ] Define faces of dimension `r` by cardinality `r+1`, facets, subcomplexes, induced orders, deletion of a vertex, stars, links and simplicial isomorphisms. Separate ambient vertices from vertices actually present.
- [ ] Define purity in dimension three and codimension-one incidence. Require each triangle to belong to one or two tetrahedra. Define the boundary as the subcomplex generated by triangles of degree one.
- [ ] Encode orientations by a sign relative to ordered vertices. Prove the incidence sign `ε(τ)(−1)ʲ` for deletion of vertex `j` and cancellation along every interior triangle. Track sign changes under permutations.
- [ ] Define an embedded patch and an exterior whose intersection is exactly the specified interface subcomplex. Prove compatible gluing, the incidence count, preservation of orientation and the description of the resulting boundary.
- [ ] For general boundary gluing, track which interface vertices and edges remain external. For closed patch replacements first specialize to an entire closed interface, where all its cells become internal.

**Client test.** Construct a single tetrahedron, two tetrahedra glued along one face and the oriented boundary of a 4-simplex. Check their boundary triangles, edge counts and orientation signs.

### C2. Complementary patches and legal Pachner moves

- [ ] Construct the boundary of an ordered simplex. Partition its facets by two nonempty complementary sets of omitted vertices. Show the two generated patches have the same boundary. Reverse one induced orientation so both induce the same orientation on the common boundary.
- [ ] In dimension three specialize to the four patch shapes below. Prove the listed counts, identify the internal simplices and give explicit equivalences between the boundary indexing types.
- [ ] Define legality by embeddings and the exact exterior intersection, or by the equivalent star/link criterion. A `2 → 3` move must introduce a genuinely absent edge. A `1 → 4` move needs a fresh vertex. Check the inverse moves have the entire required star.
- [ ] Construct replacement rather than assuming the resulting complex is valid. Prove that the inverse restores the old complex up to relabeling, that orientations glue, and that the external boundary is unchanged.
- [ ] Define the relation generated by legal moves, inverse moves and oriented simplicial isomorphisms. Keep the definition independent of the category and of the state sum.

| Local patch | Internal vertices | Internal edges | Internal triangles | Boundary triangles |
| --- | ---: | ---: | ---: | ---: |
| One tetrahedron | 0 | 0 | 0 | 4 |
| Four around a new vertex | 1 | 4 | 6 | 4 |
| Two sharing a face | 0 | 0 | 1 | 6 |
| Three around a new edge | 0 | 1 | 3 | 6 |

**Client test.** Check both legal moves in both directions. Reject the diagonal-edge collision and the collapse of a vertex with an extra incident tetrahedron. No geometric realization is needed.

### C3. Spherical dimensions, oriented faces and duality

- [ ] Prove `d₀ = 1`, `dᵢ ≠ 0`, `d(iᘁ) = d(i)`, `d(a) d(b) = ∑ c, N(a,b;c) d(c)` and `K ≠ 0`. Identify `K` with the sum of paired squared norms for the chosen spherical pivot. Avoid an unnecessary restriction to `ℂ`.
- [ ] Derive `∑ b, N(a,b;c) d(b) = d(a) d(c)` by Frobenius reciprocity, then `∑ a, ∑ b, d(a) d(b) N(a,b;c) = K d(c)`. Keep these lemmas independent of triangulations.
- [ ] Label the edge `i < j` by `Xᵢⱼ` and its reverse by the dual. For `i < j < k` set `V(ijk) = Hom(Xᵢₖ, Xᵢⱼ ⊗ Xⱼₖ)`. Use the opposite Hom space for a reversed triangle and S1 to identify it with the linear dual.
- [ ] Construct the maps for cyclic rotation and orientation reversal of a triangle. Prove their permutation laws, including the pivotal identification after taking two duals. Check that a shared face carries mutually dual transformations.
- [ ] Relate the categorical face space to the multiplicity slots of an extracted recoupling. Record exactly how the scalar projection pairing differs from the trace pairing by `dᵢₖ`.

**Client test.** Reverse a face twice and rotate three times. Recover the identity after the comparison maps. Test a non-self-dual edge label and more than one channel in a face.

### C4. Generalized tetrahedral tensors

- [ ] On `[0123]`, use six labels. Set `x = X₀₂`, `y = X₁₃`. For fixed outer edges form `Lₓ = V(023) ⊗ₖ V(012)` and `Rᵧ = V(123) ⊗ₖ V(013)`. Identify their sums over `x` and `y` with the two bracketings of the threefold fusion space.
- [ ] Use the associator to construct `F : (⨁ₓ Lₓ) ≃ₗ[k] (⨁ᵧ Rᵧ)`. Compare its block coefficients with the existing left-path row and right-path column conventions. Write out any transposition introduced by matrix notation.
- [ ] Define the two oriented tetrahedral forms by trace closure of the four face maps, or equivalently by normalized blocks. With the above leg order prove the crossing identities
  `Fₓ→ᵧ = dᵧ Z⁺ₓ→ᵧ` and `(F⁻¹)ᵧ→ₓ = dₓ Z⁻ᵧ→ₓ`.
  Verify the normalization independently against the categorical trace. Reversing the order of the two tensor factors in the face convention changes the corresponding associator convention.
- [ ] Convert both linear maps to tensors on the four signed boundary faces using C0.1. Prove covariance under changes of multiplicity bases, representatives and duality comparisons.
- [ ] Prove covariance under adjacent vertex transpositions with dualized edges and transported face factors. Derive the full permutation law and the orientation-reversed version. Raw scalar F-symbols need not have tetrahedral symmetry in an arbitrary gauge.
- [ ] Prove cancellation of face transports on gluing. Derive independence of the auxiliary vertex order for a fixed colored patch, with explicit transport on its boundary.

**Client test.** Compare the trace formula and the path matrix on a tetrahedron, compute a permutation reversing its orientation, and test a change of basis mixing two multiplicity slots.

### C5. Relative and closed state sums

For a patch `P` and fixed boundary coloring `λ`, use the following convention. The symbol `Contract` pairs only the two occurrences of each internal triangle. The remaining ports form a boundary tensor.

```text
Z(P, λ) = K^(−|V_int(P)|) ·
          ∑ extensions c of λ, (∏ e ∈ E_int(P), d_(c e)) ·
            Contract(⊗ τ ∈ Tet(P), Z^ε(τ)(τ,c))

TV(T)   = K^(−|V(T)|) ·
          ∑ edge colorings c, (∏ e ∈ E(T), d_(c e)) ·
            Contract(⊗ τ ∈ Tet(T), Z^ε(τ)(τ,c))
```

- [ ] Define the boundary tensor space depending on `λ`. Construct the network directly from face incidences and verify that precisely the internal triangles are contracted.
- [ ] Sum over internal edge labels. Account for face multiplicities either by tensor contraction or by expanding in dual bases. Prove that these two calculations agree and never sum over the same slots twice.
- [ ] Prove that a closed complex gives a scalar, the empty complex gives `1`, and disjoint unions multiply. Prove invariance under vertex relabeling, representative changes, auxiliary ordering and changes of face bases.
- [ ] Derive the formula for gluing two patches along a complete closed interface `Σ`. For each interface coloring insert exactly `K^(−|V(Σ)|) ∏ e ∈ E(Σ), d_(c e)` before summing over shared labels. Prove the relative version with any remaining exterior boundary.
- [ ] Deduce that equality of relative tensors for every common boundary coloring implies equality after gluing to any legal exterior, by C0.2. Require the same boundary identification in the combinatorial and linear statements.

**Client test.** Recover a single tetrahedral tensor from the relative definition. Check the internal-face contraction for two distinct tetrahedra sharing one triangle. Its edges and vertices remain on the boundary. Verify a closed example directly and by splitting into complementary patches.

### C6. Orthogonality and the local 2 ↔ 3 identity

- [ ] From both inverse identities for `F` prove weighted orthogonality. In the notation of C4 the endomorphism
  `dₓ ∑ᵧ dᵧ (Z⁻ᵧ→ₓ ∘ Z⁺ₓ→ᵧ)` is `𝟙` on `Lₓ`. Prove the off-diagonal zeros and the analogous identity on `Rᵧ`.
- [ ] Write the pentagon as equality of two linear maps between fourfold fusion-tree spaces. Expand its blocks, keeping the intermediate simple label and all trivalent multiplicities separate.
- [ ] Substitute the two crossing identities from C4. Cancel common nonzero factors and prove the weighted Biedenharn–Elliott identity, including the explicit permutations of tensor factors.
- [ ] For a fixed boundary coloring, identify the contraction of the two-tetrahedron patch with the short side of the pentagon. On the other side sum the three-tetrahedron contraction over the new edge with weight `dₓ`. Show that the three internal face pairings supply the required multiplicity sums.
- [ ] Apply C4 to obtain all compatible orders and orientations. Conclude `Z(P₂,λ) = Z(P₃,λ)` in the common six-face boundary space for every `λ`.

**Client test.** Instantiate [Barrett–Westbury, Proposition 5.2](https://arxiv.org/pdf/hep-th/9311155#page=20) as an equality of boundary maps. Check a zero channel and an example in which the new edge has several admissible labels.

### C7. The local 1 ↔ 4 identity

- [ ] Name the new vertex and its four incident labels `a,b,c,d`. Identify the tensor of the subdivided patch as the contraction of four tetrahedral tensors across six internal faces.
- [ ] Apply the C6 identity inside a partial trace. This is an algebraic identity on tensors, so it does not require an intermediate legal Pachner move in the exterior.
- [ ] Use weighted orthogonality to remove a pair of opposite tetrahedral maps. Evaluate the trace of the identity on the remaining face space as its ordinary vector-space dimension `N(a,b;c)`.
- [ ] Perform the remaining weighted dimension sums using C3. Prove the unnormalized interior edge sum is exactly `K` times the original tetrahedral tensor. Cancel the new vertex factor `K⁻¹`.
- [ ] Transport across orders and orientations to prove `Z(P₁,λ) = Z(P₄,λ)` in the common four-face boundary space for every `λ`.

**Client test.** Check the intermediate factor `K` before normalization and the final equality after normalization, following [Barrett–Westbury, Lemmas 5.3–5.4](https://arxiv.org/pdf/hep-th/9311155#page=21). Use an example with `K ≠ 1` so that an omitted vertex factor is observable.

### C8. Global Pachner invariance

- [ ] For an embedded legal move identify the common interface, unaffected exterior data and induced component of each global coloring. Construct the finite reindexing explicitly. A bijection between the two sets of interior colorings is neither expected nor needed.
- [ ] Use the replacement theorem of C5 with C6 or C7 to prove invariance of the full sum for a single `2 → 3` or `1 → 4` move. Obtain the reverse moves by symmetry. Extend to relative state sums for interior moves fixing the outer boundary.
- [ ] Prove invariance under a finite chain of moves and oriented simplicial isomorphisms. Define the induced function on equivalence classes and its value on a representative.
- [ ] Export the unconditional target for a spherical fusion category `C` and a move witness between actual closed oriented complexes.
  **`PachnerEquivalent T T' → TV C T = TV C T'`**.
  No hypothesis may supply the local identities or global invariance for `C`.

**Client test.** For each move take the exterior to be the cone on the patch boundary with a fresh apex. Verify legality and both closed scalar equalities by the general theorem. Also test a sequence using a fresh vertex, an inverse move and a relabeling.

### C9. Boundary spaces and sewing

- [ ] For a triangulated boundary `Σ` form the direct sum over boundary colorings of its tensor spaces. Construct the pairing with the oppositely oriented boundary using the interface weights from C5.
- [ ] Prove the pairing is perfect and gluing agrees with contraction, including empty and disconnected boundaries. For partial interfaces prove the weight formula counting exactly the cells becoming internal.
- [ ] Convert relative amplitudes into linear maps with incoming and outgoing boundary components. Verify compatibility with disjoint union and composition wherever the glued complexes satisfy the incidence conditions.
- [ ] Distinguish the raw triangulation-dependent space from a physical TQFT state space. For a chosen triangulated cylinder, a proof of idempotence requires a comparison of the glued cylinder with the original relative to its boundary. Supply explicit relative move sequences or defer this comparison to 9D.
- [ ] Record the further requirements for independence of boundary triangulation and a functor on geometric bordisms. These are separate from the proof of C8.

**Client test.** Evaluate a relative tensor as a map and check that gluing against a second patch gives the composite with exactly the expected interface factor.

### C10. Regression examples in increasing difficulty

Implement each example as soon as its prerequisites are ready. A small suite should exercise both local moves before the larger examples.

| Order | Example | Check |
| --- | --- | --- |
| 1 | `Vec` | Every admissible weight is one. Verify both patches, the empty complex and a closed sum. |
| 2 | `Vec_G` with its standard spherical structure | For finite `G` identify admissible labels with flat edge assignments and derive `TV(T) = card(Flat(T,G)) / card(G)^card(V(T))`. For the boundary of a 4-simplex recover `1 / card(G)`. |
| 3 | `Vec_G^ω` | Derive the ordered cocycle product with the sign fixed by C4. Check invariance under a coboundary by cancellation on internal faces. |
| 4 | Fibonacci and Ising | Test nontrivial recoupling, more than one intermediate edge label and the vertex normalization. |
| 5 | A realized category with multiplicities | For example, build or reuse `Rep(A₄)` and verify that the three-dimensional simple occurs twice in its tensor square. Test an invertible non-diagonal basis change. A numerical fusion table alone cannot test the tensor maps. |
| 6 | `SU(2)ₖ` | Compare the general categorical weights with the [existing Racah results](results/Models/SlTwo.lean) after matching gauges and pivotal conventions. |

### Finite gauge theory as an independent comparison

The [finite gauge reader](results/TQFT/FiniteGaugeTheory.lean) treats the untwisted count on the path component of a basepoint. For these path integrals the holonomy sets must be finite. Finite generation of the fundamental group suffices.

- [x] Express `Z(X) = |Hom(π₁ X,G)| / |G|` as a sum of inverse automorphism orders and prove basepoint and homotopy invariance.
- [x] Construct the state space of functions on conjugacy classes of fields. Prove `Z(X × S¹) = Tr(id on V(X))` using the fundamental group of the topological product.
- [x] Use two stereographic charts to prove simple connectivity of `Sⁿ` for `n ≥ 2`. Compute `Z(S³) = |G|⁻¹`, `Z(S² × S¹) = 1` and the commuting triple count on `T³`. The [client](Tests/FiniteGauge.lean) specializes to the two-element gauge group.
- [x] For `Γ ⋊ₑ ℤ`, prove the trace formula for the actual action on functions on `Hom(Γ,G)/G`. Show that inner automorphisms act trivially.
- [ ] Construct the fundamental group identification for general topological mapping tori. Compare the connected count with the triangulated `Vec_G` state sum from C10.

## 9D — From presentations to manifolds and bordisms

Use compact oriented piecewise-linear (PL) manifolds throughout. Record boundary parametrizations, collars and the equivalence relation on each type of geometric input. Use the same model of closed 3-manifolds for surgery and triangulations.

### D1. Framed isotopy and ribbon coherence

- [ ] Construct the category of embedded oriented framed tangles with fixed boundary data. Define stacking, juxtaposition, duals and twist on ambient isotopy classes relative to the boundary.
- [ ] Prove the geometric coherence theorem for the free ribbon category of A3. Realize diagrams as tangles, show that generic projections give inverse maps on morphisms and prove independence of projection. Specify how labeled coupons and their attaching intervals behave under isotopy.
- [ ] Transport A4 to a ribbon functor on tangles. For a colored framed link `L`, prove that `RT(L) ∈ End(𝟙_ C)` depends only on its framed isotopy class. Use A5 to obtain scalar invariants when the unit has scalar endomorphisms.

**Client test.** Compare projections of one embedded Hopf link. Adding one framing twist on a simple component should multiply the value by `θᵢ`.

### D2. Kirby calculus and surgery presentations

- [ ] Construct `S³_L` by removing tubular neighborhoods of the components of an integrally framed link `L ⊂ S³` and filling the boundary tori using the framing slopes. Prove independence of the auxiliary choices.
- [ ] Prove the Lickorish–Wallace theorem. Every connected closed oriented 3-manifold admits such a surgery presentation.
- [ ] Prove both directions of Kirby's theorem. An orientation-preserving PL homeomorphism `S³_L ≅ S³_L′` exists exactly when framed isotopies, handle slides and addition or removal of isolated `±1`-framed unknots relate the two links. Match these moves with A6.

**Client test.** Identify surgery on the empty link and on each signed stabilization with `S³`. Identify surgery on the zero-framed unknot with `S¹ × S²`.

### D3. The RT invariant of a closed 3-manifold

- [x] At the level of presentations, prove the [split surgery formula](CatLib/TQFT/SplitSurgery.lean) and compute the standard unknot presentation of `L(p,1)`. For spherical centers, [LensSurgery](CatLib/TQFT/LensSurgery.lean) identifies the vacuum matrix entry with the normalized regular indicator in positive framing and detects the exact Frobenius–Schur period. The diagram family and its linking matrix are supplied separately.

- [ ] For a modular tensor category `B` and a choice `D² = K_B`, evaluate the `n` components of a surgery link in the Kirby color. With `σ(L)` the signature of its linking matrix, prove the formula
  `RT_B(S³_L) = D^(−n−1) · (D / p+)^σ(L) · F_B(L; Ω,…,Ω)`
  using [surgeryScalar](CatLib/ModularFunctor/SurfaceInvariants.lean) with the constructed link evaluation and signature.
- [ ] Use A6, D1 and D2 to prove independence of the presentation and define `RT_B(M)` on oriented homeomorphism classes. Extend by multiplication over connected components, with `RT_B(∅) = 1`.
- [ ] Prove the connected sum law `RT_B(M # N) = D · RT_B(M) · RT_B(N)` for connected inputs by identifying the surgery operation on a split link.

**Client test.** Derive `RT_B(S³) = D⁻¹` and `RT_B(S¹ × S²) = 1` from D2. Compare two presentations of a lens space related by a slide and stabilization.

### D4. Modular functors on surfaces

- [ ] On each compact oriented surface `Σ` with labeled parametrized boundary, prove existence and connectedness of markings and completeness of the B4–B5 relations. Include the low-complexity surfaces. Identify the geometric groupoid using endpoint identifications as in B6.
- [ ] Descend the blocks and sewing maps of 9B to a modular functor from a modular tensor category `B`. Prove naturality under homeomorphisms, independence of marking, compatibility with disjoint union and sewing, and the vacuum and duality axioms. Retain the anomaly convention of B5.
- [ ] For arbitrary genus construct the linear action of the central extension of the mapping class group preserving the boundary data. On nonzero blocks derive `ρ_Σ : Mod(Σ) → PGL(V_B(Σ))`. Prove isotopy invariance and compatibility with sewing.

**Client test.** Recover CatLib's genus-one generators and verify a relation between Dehn twists on a genus-two surface after changing the marking.

### D5. Triangulations and Pachner connectivity

- [ ] Prove that every closed oriented PL 3-manifold admits a triangulation of the kind used in C1. Show that each allowed move preserves its oriented PL type.
- [ ] Prove the converse using Pachner connectivity. For two triangulations of the same oriented PL manifold, construct a chain of the C2 moves and relabelings. Establish the relative version for compact manifolds with fixed common boundary triangulation, including extension of boundary triangulations.
- [ ] Apply C8 to define `TV_C(M)` independently of the triangulation. Prove invariance under oriented PL homeomorphisms and multiplicativity for disjoint unions.

**Client test.** Compute the same closed invariant using the boundary of a 4-simplex and a subdivision, without taking a move sequence as an input.

### D6. The TV bordism functor

- [ ] Form the oriented 3-bordism category with composition by gluing and tensor product by disjoint union. Prove the gluing laws up to boundary-preserving PL homeomorphism.
- [ ] For triangulations `T,U` of a surface `Σ`, use C9 and D5 to construct the cylinder map `P(T,U)`. Prove `P(U,V) ∘ P(T,U) = P(T,V)`. Deduce idempotence of `P(T,T)` and canonical isomorphisms between its images for different triangulations.
- [ ] Define the physical state space by `V_C(Σ) = im P(T,T)`. Show that relative amplitudes induce linear maps on these images and define a symmetric monoidal functor to finite-dimensional vector spaces. Recover D5 for bordisms `∅ ⟶ ∅`.

**Client test.** Glue two differently triangulated cylinders. Verify the identity on the physical space and compute the trace of the identity by closing the cylinder.

## 9E — Comparison of TV and RT

**Target.** For a spherical fusion category `C` over an algebraically closed field of characteristic zero and a closed oriented 3-manifold `M`, prove

**`TV_C(M) = RT_{Z(C)}(M)`.**

- [ ] Use [modularCenterOver](results/Modular/ModularCategories.lean) with the ribbon structure induced by the given spherical structure. Apply [center_ribbon_globalDimension_square_over](CatLib/FusionCategory/Center/DimensionSquare.lean) to get `K_{Z(C)} = K_C²`. Extend the [center Gauss sum calculation over ℂ](results/Modular/ModularData.lean) to the target field and prove `p+ = p− = K_C`. Choose `D_{Z(C)} = K_C`, so the surgery anomaly factor is one.
- [ ] Construct a basis of the TV torus space by solid tori with core lines labeled by simples of `Z(C)`. Define the line evaluation using half-braidings, prove the basis theorem and compute the coefficients of the surgery filling vector in this basis.
- [ ] Evaluate the TV map of a framed link exterior on these basis vectors. Identify the result with the ribbon link evaluation in `Z(C)`, including the normalization from `S³`. Glue the solid tori back and compare the resulting sum term by term with D3.
- [ ] Deduce the equality for all `M` by D2 and disjoint union. The two sides must use the independently constructed invariants of D5 and D3. A natural equivalence of the full bordism functors would require a separate proof.

**Client test.** Recover the common values `K_C⁻¹` on `S³` and `1` on `S¹ × S²`. For `Vec_G`, compare the flat-label count of C10 with the center surgery calculation on a lens space.

## 9F — Boundaries and topological defects

Start with the TV theory of D6. Incoming and outgoing surfaces carry state spaces and serve as gluing interfaces. A physical boundary carries a boundary condition and can meet those surfaces along a corner.

- [ ] Define decorated bordisms with collars and corners. Specify the strata, incidence and orientation rules for bulk regions, physical boundaries, separating walls, defect lines and junction points. Construct gluing and disjoint union for matching decorations.
- [ ] Label bulk regions by spherical fusion categories, boundary conditions by finite semisimple module categories and walls by bimodule categories with compatible traces. Describe a boundary as a wall to `Vec`. Label lines between wall labels by bimodule functors and point junctions by bimodule natural transformations. Reuse [module categories](results/Algebras/AlgebraObjectsAndModules.lean) and [categorical Morita theory](results/Algebras/CategoricalMoritaTheory.lean).
- [ ] Construct local tensors from the actions, module constraints, traces and junction maps. Prove invariance under changes of adapted triangulation and isotopies of the labeled strata. Establish relative move connectivity with fixed gluing data.
- [ ] Extend D6 to a symmetric monoidal functor on decorated bordisms. Prove the sewing laws at boundaries and across walls, removal of the regular identity wall and recovery of the original TV functor on undecorated inputs.

**Client test.** Compute a cylinder with a specified physical boundary condition. Insert and remove the regular wall. Glue two compatible line segments and identify the induced map with the composition prescribed by their labels.

## Acceptance criteria

- [ ] **9A** has a typed evaluation functor and a closed-link invariant on the stated presentation. A client derives both Kirby identities for actual diagrams.
- [ ] **9B** constructs sewing isomorphisms and operator relations from a modular category. The exported action names its precise group and anomaly convention. The projective representation carries the actual state space.
- [ ] **9C** defines relative and closed sums, proves tensor identities with arbitrary boundary data and proves both moves inside arbitrary legal exteriors. Its imports should allow the entire TV proof without a braiding on `C`.
- [ ] **9D** exports framed link and closed 3-manifold invariants, a modular functor with geometric mapping class group actions in every genus and the TV bordism functor. Clients can use them without providing presentation or connectivity theorems.
- [ ] **9E** compares the two invariants on the same manifold with the specified normalization. The client supplies neither a surgery link nor a triangulation.
- [ ] **9F** assigns spaces and maps to decorated surfaces and bordisms and proves gluing and independence of the auxiliary choices.
- [ ] Add a standalone `Tests/*.lean` client per milestone with examples and `#print axioms` on its public results. Test the minimal intended imports and the subject umbrella. A client for each main theorem should restate the conclusion without proof-shaped inputs.
- [ ] Add compact navigation files under `results/` for ribbon calculus, surgery, modular functors, TV, the comparison theorem and defects. Link definitions and key theorems using documented `#check` groups. Register the readers and update the subject imports when the modules exist.
- [ ] Run `lake build` for affected modules and readers, `lake env lean Tests/<Client>.lean` for each client and a final full `lake build`. Confirm that the main results depend only on standard Lean axioms. Record sources, conventions and any outstanding hypotheses.

## Mathematical references

- **Finite gauge theory.** [Freed and Quinn, *Chern–Simons Theory with Finite Gauge Group*](https://arxiv.org/abs/hep-th/9111004), §2, for the finite path integral and its normalization.

- **9A.** [Reshetikhin and Turaev, *Ribbon graphs and their invariants derived from quantum groups*](https://doi.org/10.1007/BF02096491) for ribbon evaluation. [Shum, *Tortile tensor categories*](https://doi.org/10.1016/0022-4049(92)00039-T) for the geometric coherence theorem.
- **9B.** [Bakalov and Kirillov, *On the Lego–Teichmüller game*](https://arxiv.org/abs/math/9809057) for markings and moves. [Gilmer and Masbaum, *Maslov index, Lagrangians, Mapping Class Groups and TQFT*](https://arxiv.org/abs/0912.4706) for central extensions.
- **9C.** [Barrett and Westbury, *Invariants of Piecewise-Linear 3-Manifolds*](https://arxiv.org/abs/hep-th/9311155), especially §§2–3 and Proposition 5.2, Lemmas 5.3–5.4. Their triangle convention orders the factors as `X₁₂ ⊗ X₀₁`. Translate coherently to the C3 convention without assuming a braiding.
- **9D.** [Kirby, *A calculus for framed links in S³*](https://webhomes.maths.ed.ac.uk/`v1ranick/papers/kirbycal.pdf) for surgery presentations and [Lickorish, *Simplicial moves on complexes and manifolds*](https://arxiv.org/abs/math/9911256) for triangulations.
- **9E.** [Turaev and Virelizier, *On two approaches to 3-dimensional TQFTs*](https://arxiv.org/abs/1006.3501), especially §13 for the surgery comparison.
- **9F.** [Meusburger, *State sum models with defects based on spherical fusion categories*](https://arxiv.org/abs/2205.06874) for defect labels, local tensors and triangulation independence.
