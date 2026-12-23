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

## Lemmas 3.3 and 3.5

There is a scalar discrepancy in [Lemma 3.3](https://arxiv.org/pdf/1608.04435v3#page=6).
Use the paper’s cocycle $w=\omega^{-1}$ and put $a'=g^{-1}ag$.
On $H\cap gLg^{-1}$ the [operators](../../CatLib/FusionCategory/Pointed/FiberAction.lean)
$\pi(a)=R(a')^{-1}L(a)$ have multiplier

$$
c_g(a,b)=\frac{\psi(a,b)}{\xi(a',b')}
\frac{w(a,b,g)w(g,a',b')}{w(a,g,b')}.
$$

The proof constructs both translations as linear equivalences on the actual
homogeneous fibers and uses the three associativity relations, without a
dimension-one assumption. Inverting the right translation out of degree
$g$ uses $w(g,a',(a')^{-1})$. The printed $u_g$ uses $ag$ in the first slot.

For the normalized cochains of the paper, the
[three-cocycle calculation](../../CatLib/GroupTheory/ConjugationMultiplier.lean)
and its [restriction to the intersection](../../CatLib/FusionCategory/Pointed/FiberMultiplier.lean)
give $\alpha_g=c_g\,d\lambda_g$ for the printed $\alpha_g$, where

$$
\lambda_g(a)=w(ag,a',(a')^{-1})/w(g,a',(a')^{-1}).
$$

Thus Lemma 3.5 holds. Rescaling $\pi(a)$ by $\lambda_g(a)$ realizes
the printed multiplier. Replacing $ag$ by $g$ in $u_g$ gives the multiplier
of the operators as defined.

The [counterexample](../../CatLib/FusionCategory/Pointed/FiberScalarExample.lean)
takes $G=H=L=C_3$ with generator $a$, $g=1$ and the regular bimodule.
Set $\psi=\xi$ equal to $-1$ at $(a,a)$ and $1$ elsewhere, with $w=d\psi$.
Over any characteristic-zero field, $c_1(a,a)=1$ and $\alpha_1(a,a)=-1$.
The two sides of the printed operator equation differ on the identity
basis vector.

The Kac–Paljutkin example is outside this reader.
