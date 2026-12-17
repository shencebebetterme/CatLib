# On the Equivalence of Module Categories over a Group-Theoretical Fusion Category

Sonia Natale · [arXiv:1608.04435v3](https://arxiv.org/abs/1608.04435v3) · [Lean](Main.lean) · [Axiom checks](../../Tests/ModuleConjugacy.lean)

The two tests compare subgroup data $(H,ψ)$ and $(L,ξ)$ over an algebraically closed field of characteristic zero. CatLib uses right algebra modules with a left category action. The paper uses the opposite handedness. Write $ω$ for CatLib’s associator, the inverse of the cocycle in §2.3 of the paper. The proofs also allow unnormalized cochains.

## Theorem 1.1

Choose $x$ with $H=xLx^{-1}$ and write $a'=x^{-1}ax$. The [scalar test](../../CatLib/FusionCategory/Pointed/ExplicitConjugacy.lean) asks whether there is such an $x$ and a map $s:H→k^×$ satisfying

$$
ψ(a,b)s(ab)=s(a)s(b)\frac{ω(a,b,x)ω(x,a',b')}{ω(a,x,b')}ξ(a',b').
$$

Reindexing by $a',b'$ gives (1.2). The fraction accounts for the change of basepoint. It comes from comparing [left, mixed and right associativity](../../CatLib/FusionCategory/Pointed/SubgroupActions.lean) on the same homogeneous vector. Both translations preserve nonzero vectors, so on the translated free module they differ by [a scalar](../../CatLib/FusionCategory/Pointed/TranslationScalars.lean). For sufficiency the internal endomorphism algebra carries a tautological action. Dividing by its rescaling produces the algebra isomorphism required by [Ostrik’s module classification](../P2006_Ostrik_DrinfeldDoubleModules/README.md). The result for every group-theoretical category is `moduleParameters_eq_iff`.

## Theorem 1.2

The [conjugate subgroup algebra](../../CatLib/FusionCategory/Pointed/ConjugateAlgebra.lean) has support $xLx^{-1}$ and product given by the corrected cochain. An algebra isomorphism forces equality of supports by comparing fiber dimensions. On equal supports it is exactly a basis rescaling. This proves the algebra criterion in the explicit subgroup model.

The Kac–Paljutkin example and the comparison with the other multiplier in Lemma 3.5 are outside this reader.
