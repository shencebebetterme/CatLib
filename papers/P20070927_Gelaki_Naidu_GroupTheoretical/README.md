# Some properties of group-theoretical categories

Shlomo Gelaki and Deepak Naidu · [preprint](https://arxiv.org/abs/0709.4326) · [Lean reader](Main.lean) · [axiom audit](../../Tests/DoubleCosetGrading.lean)

## Double-coset support

* Lemma 3.6 gives an [order isomorphism](../../CatLib/GroupTheory/DoubleCosetSupport.lean) between closed supports in H ∖ G / H and intermediate subgroups. Only the support of a product is needed. No assertion of associativity of the 0–1 structure constants is used.
* Proposition 3.7 holds [at every stage](../../CatLib/GroupTheory/DoubleCosetSeries.lean). The subgroup at step n + 1 is the normal closure of H in the subgroup at step n. Thus the first trivial stage is the defect of H, and termination is equivalent to subnormality.
* Remark 4.2 gives a [group grading](../../CatLib/FusionRing/Grading/DoubleCosetQuotient.lean) by the quotient by the normal closure of H. Surjectivity passes to this grading.

## Why the two bounds in Proposition 3.5 differ

[Definition 3.3](https://arxiv.org/pdf/0709.4326#page=5) measures products of whole components. The adjoint series uses products of a simple with its own dual. In [Vec over S₃](../../CatLib/Models/GradedVec/DoubleCosets.lean), coarsen the usual grading by the stabilizer of 0. There are [two labels](../../CatLib/GroupTheory/DoubleCosetS3.lean), with the Fibonacci rule x² = 1 + x. Both labels occur in the product of the x component with itself. Each simple line tensored with its dual gives only the unit. Thus the source is nilpotent and the label series never terminates.

The [upper bound](../../CatLib/FusionRing/Grading/DoubleCoset.lean) needs only compatibility. For the lower bound, `FullProducts` requires every simple pair to realize every allowed output degree, with every input degree represented. Under this hypothesis the image agrees with the series at each stage. The [categorical criterion](../../CatLib/FusionCategory/Grading/DoubleCoset.lean) computes the neutral adjoint series inside the ambient category.

## The concrete category C(G,ω,H,ψ)

[Theorem 4.1](../../CatLib/FusionCategory/Pointed/DoubleCosetGrading.lean) uses actual twisted subgroup bimodules over an algebraically closed field of characteristic zero. The [support calculation](../../CatLib/FusionCategory/Pointed/BimoduleSupport.lean) starts with a nonzero vector of degree x in P. It gives a split inclusion of the free right module on the line of degree x. Tensoring over the subgroup algebra with Q exhibits the translate by x of Q as a retract. This proves the full product condition. A simple quotient of the free bimodule on a line is supported on a single double coset.

The neutral simples are precisely those supported on H. The [neutral tensor equivalence with Rep(H)](../../CatLib/FusionCategory/Pointed/NeutralEquivalence.lean) sends a bimodule to the multiplicity space of the regular right module. The translations on the source and target of a morphism have matching twists, so [their conjugation action](../../CatLib/TensorCategory/Module/Stabilizer.lean) satisfies the ordinary group law. Composition gives the tensor comparison. It is invertible because [all right summands are regular](../../CatLib/FusionCategory/Pointed/NeutralSupport.lean). Intertwiners lift by Eilenberg–Watts. The [free left module on the regular right module](../../CatLib/FusionCategory/Pointed/NeutralGenerator.lean) represents this fibre functor and has |H| independent endomorphisms forming a basis. Hence the neutral category has dimension |H| and the embedding is essentially surjective.

[Corollary 4.3](../../CatLib/FusionCategory/Pointed/DoubleCosetNilpotence.lean) follows in both directions. For Rep(H), the common kernel at stage n of the adjoint series is [the nth term of the upper central series of H](../../CatLib/Models/FiniteGroupRepresentations/Nilpotence.lean). If C terminates by stage n, H has class at most n. If H has class at most n and subnormal defect at most d, C terminates by d + n. The [Fitting subgroup argument](../../CatLib/GroupTheory/Fitting.lean) identifies subnormal nilpotent subgroups of a finite group with those having nilpotent normal closure.

## Simple objects

[Theorem 5.1](../../CatLib/FusionCategory/Pointed/DoubleCosetSimples.lean) identifies simple objects over HxH with irreducible projective representations of H ∩ xHx⁻¹. The representations act on the actual fibres at x. Right actions of the opposite group express left actions here. For normalized ω and ψ, [StabilizerClassification](../../CatLib/FusionCategory/Pointed/StabilizerClassification.lean) gives the classification with exactly (1) and (2). [StabilizerBasis](../../CatLib/FusionCategory/Pointed/StabilizerBasis.lean) chooses the representing vectors in the homogeneous line summands. Precomposing by these endomorphisms performs the specified translations on each fibre.

1. The free right module on the line of degree x is simple. Its [stabilizer inside H](../../CatLib/FusionCategory/Pointed/DoubleCosetStabilizer.lean) consists of a with x⁻¹ax in H.
2. The [free left module](../../CatLib/TensorCategory/Module/FreeStabilizer.lean) on this object represents evaluation at x. Its endomorphisms have a basis indexed by the stabilizer. Products are nonzero multiples of basis vectors by the [subgroup algebra multiplication](../../CatLib/Models/GradedVec/Twist/SubgroupDecomposition.lean).
3. [Normalization](../../CatLib/RepresentationTheory/Projective/NormalizeBasis.lean) yields the multiplier. The [general correspondence](../../CatLib/RepresentationTheory/Projective/EndBasis.lean) proves irreducibility, existence and uniqueness of the simple label for each irreducible projective action. [Transport to the fibres](../../CatLib/RepresentationTheory/Projective/FiberClassification.lean) preserves the multiplier.

## Invertibles

For a simple bimodule, [invertibility](../../CatLib/FusionCategory/Pointed/BimoduleInvertible.lean) is equivalent to simplicity as a right module. Equivalently its fibres have rank one throughout a single normalizer coset and vanish elsewhere. The [homomorphism to N_G(H)/H](../../CatLib/FusionCategory/Pointed/NormalizerHom.lean) has kernel exactly the invertibles with nonzero identity fibre.

Theorem 5.2 has two checked descriptions. The intrinsic one uses the extension by characters. The scalar one below uses the paper’s operators and corrects (5).

* The [kernel](../../CatLib/FusionCategory/Pointed/CharacterKernel.lean) is Hom(H, kˣ). [Twisting the regular left action](../../CatLib/TensorCategory/Module/RegularTwist.lean) realizes its elements. Every graded endomorphism of the subgroup algebra [comes from a unique character](../../CatLib/Models/GradedVec/Twist/SubgroupCharacters.lean).
* A normalizer coset belongs to the image K precisely when its free right line admits a [commuting left action](../../CatLib/FusionCategory/Pointed/NormalizerAction.lean). The [internal end of this line](../../CatLib/FusionCategory/Pointed/NormalizerMultiplier.lean) gives a cochain φ on H. Membership in K is equivalent to φ differing from ψ by a coboundary.
* With any section σ of the map onto K, [the crossed product isomorphism](../../CatLib/FusionCategory/Pointed/InvertibleExtension.lean) sends (χ, g) to the character twist times σ(g). Its action is induced by conjugation on the kernel. Its cocycle is determined by σ(g)σ(h)σ(gh)⁻¹. The isomorphism uses the actual group of units of the category's skeleton.

### A problem with equations (5)–(7)

[ScalarProduct](../../CatLib/GroupTheory/Naidu/ScalarProduct.lean) transcribes the multiplier (1), β in (5), the compatibility (6) and ν in (7) using the paper's right-to-left associator convention. For fixed trivializations, (6) holds exactly when (7) is multiplicative.

[ScalarCounterexample](../../CatLib/GroupTheory/Naidu/ScalarCounterexample.lean) refutes [the displayed product](https://arxiv.org/pdf/0709.4326#page=9) in characteristic zero. Take G = C₂ × C₂ with generators x, h and H = ⟨h⟩. Use representatives 1, x and ψ = 1. Set j(x,h) = 2 and all other entries to 1. Then ω = δj is normalized and trivial on H. Both multipliers and β(1,1) are trivial, so take η = 1. Equation (5) gives β(x,x)(h) = 1/2. Thus (6) fails, and (7) does not even yield a character. This issue concerns the printed formula. The intrinsic crossed product above still computes the group.

[Multiplier](../../CatLib/GroupTheory/Naidu/Multiplier.lean) compares (1) with the multiplier in a basis obtained by right translation. [StabilizerOperators](../../CatLib/FusionCategory/Pointed/StabilizerOperators.lean) identifies (1) with the multiplier of the left translation followed by the right translation in (2) on the actual fibre. This uses the opposite group and inverts the associator to convert conventions.

[CorrectedProduct](../../CatLib/GroupTheory/Naidu/CorrectedProduct.lean) gives a replacement for (5). In right-translated coordinates the product at xy contributes θₕ(x,y), the transgression of ω. Moving to the representative xy k adds θₕ(xy,k) and the regular bimodule scalar ψ(b,k)/ψ(k,k⁻¹bk), where b = (xy)⁻¹h(xy). Converting the three fibres back to (2) gives `correctedBeta`. Lean proves (6) and the character property in (7) with this coefficient for all choices of representatives.

### The corrected Theorem 5.2

* [BalancedFibres](../../CatLib/FusionCategory/Pointed/BalancedFibres.lean) evaluates the left action, right action and balancing relation on pure tensors. [BalancedNonzero](../../CatLib/FusionCategory/Pointed/BalancedNonzero.lean) uses a free right line to prove nonvanishing in the quotient.
* [StabilizerProduct](../../CatLib/FusionCategory/Pointed/StabilizerProduct.lean) computes the two successive scalars for multiplication and change of representative. [StabilizerScalars](../../CatLib/FusionCategory/Pointed/StabilizerScalars.lean) proves the resulting formula on the actual balanced tensor product in the coordinates (2).
* [StabilizerLabels](../../CatLib/FusionCategory/Pointed/StabilizerLabels.lean) specializes Theorem 5.1 to lines. Each solution of dρ = ψˣ gives a unique invertible simple class at x. [StabilizerUnits](../../CatLib/FusionCategory/Pointed/StabilizerUnits.lean) identifies K with the cosets where such a solution exists and transports multiplication to the units of the skeleton.
* In [StabilizerExtension](../../CatLib/FusionCategory/Pointed/StabilizerExtension.lean), `exists_coordinates` supplies representatives, trivializations and representative changes. For every such choice, `crossed_product` proves a group isomorphism from K × Ĥ with the corrected law to the invertible classes. It sends (g,χ) to the class with support g and scalar action η_g χ. The first coordinates multiply in K. The second coordinates multiply as ν(g,h) χ (ᵍχ′) with ν given by (7) using `correctedBeta`.

## Universal grading groups

* Lemma 6.1 constructs the [map on universal groups](../../CatLib/FusionCategory/Grading/UniversalInclusion.lean) induced by inclusion. It is injective precisely when intersecting the ambient adjoint with the subcategory gives its own adjoint.
* Lemma 6.2 identifies the [tensor automorphisms of the identity](../../CatLib/Models/FiniteGroupRepresentations/IdentityAutomorphisms.lean) of Rep(H) with Z(H). The [isomorphism of the universal group](../../CatLib/Models/FiniteGroupRepresentations/UniversalGrading.lean) with Z(H) uses finite abelian self-duality and is noncanonical.
* For a strong group grading, the [universal group of the neutral component](../../CatLib/FusionCategory/Grading/UniversalExtension.lean) embeds as the kernel of the lift to the grading group. Multiplicative representatives up to isomorphism suffice for a splitting.
* [Proposition 6.3](../../CatLib/FusionCategory/Pointed/NormalUniversalGrading.lean) constructs the split exact sequence 1 → Z(H) → U(C) → G/H → 1 and the resulting semidirect product equivalence for normal H and trivial twisting. The proof also works when the subgroup algebra maps to a twisted graded algebra on all of G. The [inclusion](../../CatLib/Models/GradedVec/Twist/SubgroupInclusion.lean) exists whenever the multiplication cochain extends compatibly. Over each coset the larger algebra contains a [unique simple summand](../../CatLib/FusionCategory/Pointed/CosetSummands.lean) up to isomorphism. Its fibres are lines, and [balanced multiplication](../../CatLib/TensorCategory/Module/AlgebraExtension.lean) on any two such summands is nonzero.
