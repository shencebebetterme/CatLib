# Third Cohomology and Fusion Categories

Alexei Davydov and Darren Simmons · [preprint](https://arxiv.org/abs/1704.02401v2) · [Lean reader](Main.lean) · [axiom checks](../../Tests/ThirdCohomology.lean)

## Pointed centers and alternation

* Proposition 2.2.1 and (7). [CentralLines](../../CatLib/Models/GradedVec/Twist/CentralLines.lean) identifies the units of the skeleton of the Drinfeld center with central degrees carrying one-dimensional projective characters. The proof computes the extra factor in multiplication on pure tensors. It works over any field and uses CatLib’s right transport convention.
* Remark 2.2.2 and Corollary 2.2.3. [PointedCenter](../../CatLib/Models/GradedVec/Twist/PointedCenter.lean) divides by the unit object's scalar to identify the kernel even for unnormalized twists. The product of the size of the commutator subgroup and the index of the image of the degree map measures the deficit in the number of invertibles. For finite G over an algebraically closed field of characteristic zero, the center is pointed exactly when G is abelian and the twist is soft.
* Lemma 2.2.4. [ThirdAlternation](../../CatLib/GroupTheory/ThirdAlternation.lean) and [SoftCohomology](../../CatLib/GroupTheory/SoftCohomology.lean) define the six-term alternation homomorphism on Mathlib’s H³ with trivial coefficients. A symmetric multiplier splits for divisible coefficients, identifying the kernel.
* Theorem 2.2.5. [AlternationSurjective](../../CatLib/GroupTheory/AlternationSurjective.lean) lifts every alternating tricharacter of a finite abelian group, even for arbitrary abelian coefficients. The proof uses cyclic factors and the commutator lemma with values in a character group. The quotient isomorphism and the pointed-center criterion give the short exact sequence in the presentation by H³ classes of twists.

### Marked pointed extensions in Theorem 2.2.5

[Representations](../../CatLib/FusionCategory/Pointed/Marked/Representations.lean) takes the actual category $\mathrm{FDRep}_k(B)$ as base, with its usual symmetry and one-dimensional objects labelled by their characters. [Extension](../../CatLib/FusionCategory/Pointed/Marked/Extension.lean) requires a fully faithful linear braided functor whose image equals its centralizer in a nondegenerate pointed braided fusion category. [Comparison](../../CatLib/FusionCategory/Pointed/Marked/Comparison.lean) uses braided equivalences with a monoidal natural isomorphism between the two markings. It proves that the isometry on invertible classes must commute with the character inclusions and that every such isometry lifts.

[Presentation](../../CatLib/FusionCategory/Pointed/Marked/Presentation.lean) constructs the marked metric group by polarizing the self-crossing form against the character lines, and realizes every metric extension. [Classification](../../CatLib/FusionCategory/Pointed/Marked/Classification.lean) takes the quotient by marked equivalence. Its group law is transported from anti-diagonal contraction. The theorem `rep_exact` checks the short exact sequence with this domain. The concrete representation model uses $k,B$ in Lean’s first universe. The comparison works in any common universe with a symmetric base presented by its character labels.

[Multiplication](../../CatLib/FusionCategory/Pointed/Marked/Multiplication.lean) proves that the law agrees with the local-module construction. For abelian $B$, the quotient by the diagonal is $B$ via $(x,y)\mapsto xy^{-1}$, so a character pulls back to $(\chi,\chi^{-1})$. The theorem `rep_product` constructs an embedding with exactly those labels on the Deligne product and condenses the image of the function algebra $k^B$. The marking is free induction on the first inclusion. [Condensation](../../CatLib/FusionCategory/Pointed/Marked/Condensation.lean) works for every connected étale algebra of dimension $|B|$ in that image. Inducing from the fiber product preserves self-braiding, so nondegeneracy of the metric quotient forces at least $|B|^2$ distinct invertibles. The global dimension shows these exhaust the local simples. The calculation concerns pointed components. Proposition 2.1.4 for arbitrary groups and the full categorical group are outside this comparison.

## Lagrangian extensions

Fix a finite abelian group B over an algebraically closed field k of characteristic zero. [LagrangianExtension](../../CatLib/GroupTheory/LagrangianExtension.lean) marks the projection E → B. Equivalently the embedded subgroup is the character group B̂. The [pairing](../../CatLib/GroupTheory/LagrangianPairing.lean) identifies this group with the kernel by evaluation against the quotient. The equivalence relation requires an isometry over B.

* Section 3.1 uses the existing Eilenberg–Mac Lane trace theorem. [MetricExtension](../../CatLib/Models/GradedVec/Twist/MetricExtension.lean) constructs the extension of a soft normalized twist. Its quadratic form sends a projective character in degree z to its value at z. [LagrangianRealization](../../CatLib/Models/GradedVec/Twist/LagrangianRealization.lean) checks this scalar on the actual half-braiding and proves the linear braided equivalence from any graded realization of the given quadratic form to the twisted center.
* Remark 3.2.2 and Corollary 3.2.3. [ExtensionClassification](../../CatLib/Models/GradedVec/Twist/ExtensionClassification.lean) identifies the isometry classes with soft classes in H³(B,kˣ). [CentralLineProduct](../../CatLib/Models/GradedVec/Twist/CentralLineProduct.lean) verifies the transported group law geometrically. The fiber product is the orthogonal complement of the anti-diagonal. Multiplying the projective characters yields a surjective homomorphism to a representative of the sum with exactly the anti-diagonal as kernel, preserving both the degree and the product quadratic form. The theorem `exact_sequence` packages injectivity, equality of image and kernel, and surjectivity.
* For the associator in Appendix A, [IsotropicDescent](../../CatLib/GroupTheory/IsotropicDescent.lean) starts from an arbitrary abelian cocycle. Four cochain changes preserve the diagonal and make the associator trivial whenever an input lies in the isotropic kernel. [QuotientAssociator](../../CatLib/GroupTheory/QuotientAssociator.lean) descends the result and the second input of the crossing to the quotient. [QuotientAssociatorUnique](../../CatLib/GroupTheory/QuotientAssociatorUnique.lean) shows that all such quotient twists have the same cohomology class by rescaling a gauge to descend along the kernel.

## Forgetting the form

Write D for the character group of B. With B as the marked quotient, [SelfDualCriterion](../../CatLib/GroupTheory/SelfDualCriterion.lean) identifies the relevant subgroup of H²(B,D) with abelian extensions whose dual is equivalent as a marked extension. [SectionPairing](../../CatLib/GroupTheory/SelfDualExtension.lean) symmetrizes the pairing using an alternating bicharacter. [LagrangianForget](../../CatLib/GroupTheory/LagrangianForget.lean) and [ForgetQuadratic](../../CatLib/Models/GradedVec/Twist/ForgetQuadratic.lean) prove that forgetting the form is a homomorphism into this group.

* Lemma 3.4.4. [SplitExtension](../../CatLib/Models/GradedVec/Twist/SplitExtension.lean) and [ExtensionSequence](../../CatLib/Models/GradedVec/Twist/ExtensionSequence.lean) identify the kernel with quadratic forms on B modulo diagonals of bicharacters. An ordinary splitting pulls the descended braiding back to B. Conversely a braiding gives a multiplicative section into the central lines.
* [Natural](../../CatLib/GroupTheory/LagrangianExtension/Natural.lean) changes the quotient along $f:A\to B$ by pulling back a soft third cohomology class. On a central line above $f(a)$, restrict the projective character along $f$ and assign degree $a$. The pairings on sections then give precisely the restricted factor set. The forgetful map and the map from quadratic forms both commute with this operation.
* Theorem 3.4.7. The natural exact sequence uses this presentation of the kernel and the character group of B[2] for the cokernel. For an element x of order dividing two, square a lift and evaluate the resulting character at x. [ExtensionObstruction](../../CatLib/GroupTheory/ExtensionObstruction.lean) checks independence of the chosen section. [ExtensionRefinement](../../CatLib/GroupTheory/ExtensionRefinement.lean) constructs a metric refinement when this character is trivial. [ObstructionSurjective](../../CatLib/GroupTheory/ObstructionSurjective.lean) lifts each character of B[2] through a cyclic image. [Restriction](../../CatLib/GroupTheory/LagrangianExtension/Restriction.lean) proves naturality for the pullback on the quotient followed by pushout along the dual map. On a factor set $j$ evaluated at a third argument this replaces all three arguments by their images.

### Swap cohomology and naturality

[Swap](../../CatLib/GroupTheory/LagrangianExtension/Swap.lean) defines $H(D)$ as skew tensors modulo $t-\tau t$, the degree-one Tate group for transposition. [Additive](../../CatLib/GroupTheory/LagrangianExtension/Additive.lean) proves additivity on maps. For $D=\mathbb Z/n$, [Cyclic](../../CatLib/GroupTheory/LagrangianExtension/Cyclic.lean) identifies it with $D[2]$ by multiplying residues.

[Example B.1.3 in v2](https://arxiv.org/pdf/1704.02401v2#page=28) claims the map $x\mapsto x\otimes x$ gives a functorial isomorphism. [Counterexample](../../CatLib/GroupTheory/LagrangianExtension/Counterexample.lean) checks three obstructions.

* In $\mathbb Z/4$ the nonzero element $2$ has $2\otimes 2=0$.
* The inclusion $\mathbb Z/2\to\mathbb Z/4$ induces zero on $H$ and a nonzero map on two-torsion. No natural isomorphism with two-torsion exists.
* Reduction $\mathbb Z/4\to\mathbb Z/2$ induces zero on $H$ and a nonzero map on $D/2D$. No natural isomorphism with the quotient by doubles exists either.

### The natural cokernel

[Cokernel](../../CatLib/GroupTheory/LagrangianExtension/Cokernel.lean) and [Exact](../../CatLib/GroupTheory/LagrangianExtension/Exact.lean) identify the cokernel with $D/2D=\widehat H^0(C_2,D)$ for the trivial action. Restriction of characters from $B$ to $B[2]$ is onto and its kernel consists of squares. The equivalence commutes with all homomorphisms. [MarkedCokernel](../../CatLib/GroupTheory/LagrangianExtension/MarkedCokernel.lean) transports it along evaluation into the double dual, so $D$ varies covariantly as in the paper.

**[Lemma 3.4.6](https://arxiv.org/pdf/1704.02401v2#page=22) fails as an assertion about functors.** The theorem `coker_counterexample` checks the naturality square on the actual cokernel for reduction modulo two. Every choice of isomorphisms with $H$ at the two cyclic groups fails. This distinguishes the functorial claim from pointwise exactness in Theorem 3.4.7.

### Theorem 3.4.7

The kernel **is** naturally isomorphic to $H(D)$. [Kernel](../../CatLib/GroupTheory/LagrangianExtension/Kernel.lean) proves additivity because the mixed term in the polarization of a quadratic form is a bicharacter diagonal. For $B$ cyclic of order $n$, [QuadraticSign](../../CatLib/GroupTheory/LagrangianExtension/QuadraticSign.lean) identifies that quotient with the sign characters $x\mapsto q(x)^n$. With a generator $\chi$ of $D$, send the sign character $\delta$ to $[\delta\otimes\chi]$.

[SignPower](../../CatLib/GroupTheory/LagrangianExtension/SignPower.lean) checks the key compatibility. If $f:A\to B$ is a map of cyclic groups with $\chi\circ f=\psi^s$ for a generator $\psi$ of the dual of $A$, the new sign character is $(\delta\circ f)^s$. This is precisely the factor contributed by the second tensor coordinate. [Coordinates](../../CatLib/GroupTheory/LagrangianExtension/Coordinates.lean) and [KernelSwap](../../CatLib/GroupTheory/LagrangianExtension/KernelSwap.lean) extend this computation to arbitrary finite direct sums, including all maps between the sums.

[TateSequence](../../CatLib/GroupTheory/LagrangianExtension/TateSequence.lean) checks the pointwise sequence
$0\to H(D)\to\mathrm{Lex}(D)\to\mathrm{Ext}(B,D)^\tau\to H(D)\to0$.
Only the last surjection needs a non-natural identification. On each cyclic summand the quotient by doubles and the two-torsion subgroup are cyclic of equal order. For a sequence natural in the group, keep $D/2D$ as the final target.

## The pentagon test for Appendix A

[Formula24.lean](Formula24.lean) checks a **counterexample to (24) as printed** in [arXiv v2, p. 26](https://arxiv.org/pdf/1704.02401v2#page=26). It concerns the formula for arbitrary section and basis choices. The classification and both of the group sequences above use independent proofs.

Take $B=C_2\times C_2$ with basis $x,y$, and $E=B\times B$ with projection to the first factor. Fix an identification $D:B\simeq\widehat B$. Start with crossing $c_0(a,b)=D(a_2)(b_1)$, and change basis by a cochain equal to $-1$ on $((x,0),(0,x))$ and $1$ elsewhere. The associator takes values in the signs, so inversion does not change it. Lean verifies normalization, both hexagons, the two equations printed after (8), the metric extension and the trivial multiplication cochain on the kernel. Use the section $s(a)=(a,0)$ except for $s(x+y)=(x+y,x)$.

At $(x,x,y,y)$, the two factors on one side of the pentagon for (24) are $1,1$. On the other side they are $1,-1,1$. Thus the displayed expression does not always define a cocycle.

### A verified expression

[QuotientAssociatorFormula](../../CatLib/GroupTheory/QuotientAssociatorFormula.lean) uses CatLib’s forward associator $\omega$ and multiplication $\eta$ with $\delta\eta=\omega^{-1}$ on the kernel. Write $s_x=s(x)$, $r=s_{x+y+z}$ and $\gamma(x,y)=s_x+s_y-s_{x+y}$. Put $u=\gamma(x,y)$, $v=\gamma(y,z)$, $w=\gamma(x+y,z)$ and $t=\gamma(x,y+z)$. The formula in this convention is

$
\frac{\omega(s_x,s_y,s_z)\,\omega(r,t,v)\,c(s_{x+y}+s_z,u)\,\eta(t,v)}
{\omega(s_x,s_{y+z},v)\,\omega(u,s_{x+y},s_z)\,\omega(r,w,u)\,c(s_{x+y},u)\,\eta(w,u)}.
$

The two reassociations at $r$ contribute the ratio $\omega(r,t,v)/\omega(r,w,u)$. The proof chooses a gauge $j$ matching the prescribed kernel multiplication and computes the discrepancy from the descended cocycle as the coboundary of $j(s_x,s_y)/j(s_{x+y},\gamma(x,y))$. This proves the pentagon and identifies the class for any section.

### Tensor category of right modules

[CentralLabels](../../CatLib/Models/GradedVec/Twist/CentralLabels.lean) and [CentralQuotient](../../CatLib/Models/GradedVec/Twist/CentralQuotient.lean) prove the categorical identification in Theorem A.1.4 with this correction. For a braided functor from the graded category to the center of a fusion category, assume that its underlying functor hits every simple object on a graded line, and that exactly the lines of kernel degree map to the unit. Then the target has a linear tensor equivalence to the graded category on the quotient with the displayed associator.

[FreeLineQuotient](../../CatLib/Models/GradedVec/Twist/FreeLineQuotient.lean) applies this to any connected étale algebra $R$ supported exactly on the kernel. The free-forgetful adjunction gives both hypotheses. The multiplication cochain can be any solution of the two algebra laws on the kernel. The result gives a tensor equivalence and does not specify its tensorator in the chosen bases.

* For the tensor product using $c_{R,Y}$, as in the paper's free-module functor, the lift to CatLib's center is braided for the reverse braiding. In the displayed expression use $c^{\rm rev}(a,b)=c(b,a)^{-1}$ throughout the crossing factors. This is `rightModules_formula`.
* For the tensor product using $c_{Y,R}^{-1}$, use $c$ as written. This is `rightModules_negative_formula`.
