# Pivotal and spherical structures on fusion categories

The [paper](https://hexagonmath.org/pdf/2612.01691v2) is by Hanlin Lin, Yilong Wang and Hao Zheng.
Import `papers.PivotalAndSpherical` and open `CatLib.LinWangZheng`.

| Statement | Lean declaration | Status |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](../PivotalAndSpherical.lean) | Proved for both signs and all four dimension products |
| Corollary 1.2 | [`corollary_1_2`](Obstruction.lean) | Proved |
| Theorem 2.1 | [`theorem_2_1_charge` and `theorem_2_1_no_pivot`](Symplectic.lean) | Proved for the paper's $D$ and every allowed field automorphism |
| Theorem 2.1, existence of a center realization | [`theorem_2_1_of_vacuum_branching`](Symplectic.lean) | Requires the adjoint vacuum algebra described below |
| Theorem 3.1 | [`theorem_3_1`](Quarter.lean) | Proved |
| Corollary 3.2 | [`corollary_3_2_of_adjoint_algebra`](Symplectic.lean) | Requires the same algebra |

## The center obstruction

A pivotal structure on $C$ induces one on its center. By Theorem 1.1
the mixed Gauss sum is $\dim C$. The positive square root of the
center dimension is also $\dim C$, since $\dim C>0$ and
$\dim Z(C)=(\dim C)^2$. Transport across a braided equivalence would
therefore give a pivotal structure of charge one on $D$. This proves
[Corollary 1.2](Obstruction.lean). The [reader](../PivotalAndSpherical.lean)
explains how the two conventions for half-braidings affect the twist.

## The symplectic example

Let $S=W(\mathfrak{sp}_6,4)$ and $\zeta=\exp(2\pi i/16)$. CatLib uses its
[quantum group model](../../CatLib/Models/WZW.lean) for $S$.
The [vector fusion graph](../../CatLib/Models/WZW/SymplecticFour/Fusion.lean)
has 35 vertices. The unit and the full rectangle $J$ have dimension one.
Every other simple has Frobenius–Perron dimension greater than two.

The square of $J$ is the unit and its self-braiding is trivial. This gives
the [connected étale algebra](../../CatLib/Models/WZW/SymplecticFour/Local.lean)
$T=\mathbf 1\oplus J$. Let $E=S_T^0$. An invertible local module has underlying
dimension two. It must contain either $\mathbf 1$ or $J$, and induction of
either gives the unit of $E$. Thus $E$ has no nonunit invertible object.
The same holds for $D=(E^\gamma)^{\boxtimes 3}\boxtimes E^{\mathrm{rev}}$.
Nondegeneracy then implies uniqueness of a pivotal structure as soon as one exists.

The [Gauss sum calculation](../../CatLib/Models/WZW/SymplecticFour/Charge.lean)
gives $\xi(S)=\zeta^5$ and

$$
\sqrt{\dim S}=8(2+2\cos(\pi/8))(2+2\cos(\pi/4)).
$$

Both factors in parentheses are totally positive. Each conjugate has the
form $|1+u|^2$ for a root of unity $u\ne-1$. Condensation preserves the
positive charge and the dimension signature. It follows that
$\xi(E^\gamma)=\zeta^{15}$ when $\gamma(\zeta)=\zeta^3$. The product
spherical structure has charge $\zeta^{45-5}=-1$. By Corollary 1.2 any
category with braided center equivalent to $D$ has no pivotal structure.

### The external input for existence

The adjoint representation gives $\mathfrak{sp}_6\hookrightarrow\mathfrak{so}_{21}$.
The normalized form on the orthogonal side is half the trace in the vector
representation. Its pullback is half the Killing form, hence four times
the normalized form of $\mathfrak{sp}_6$. The induced level is four, and
the two Sugawara charges are $4\cdot21/(4+4)=210/(1+19)=21/2$.
This is the adjoint conformal embedding.

Restriction of the level-one vacuum along this embedding gives a connected
étale algebra. See [Bergquist, Definition 20 and preceding discussion](https://arxiv.org/pdf/2611.07221#page=23)
and [Davydov, Müger, Nikshych and Ostrik, §§6.1–6.2](https://arxiv.org/pdf/1009.2117#page=30).
The [ribbon equivalence for type C](https://arxiv.org/pdf/2502.06229#page=2)
transports the affine construction to the quantum group category.
**This construction of the algebra is the step still outside Lean.**

By [Bergquist, Definition 21 and Proposition 16](https://arxiv.org/pdf/2611.07221#page=25),
its summands are indexed by even subsets $I$ of the positive roots such that
$(I+\Phi^+)\cap\Phi^+\subseteq I$ and $(I+I)\cap\Phi^+=\varnothing$.
The weight is $\sum_{\alpha\in I}\alpha$. For the nine positive roots
$2e_i$ and $e_i\pm e_j$ with $i<j$, the [kernel-checked enumeration](../../CatLib/Models/WZW/SymplecticFour/Branching.lean)
gives exactly the Dynkin labels $000,210,121,004$, once each. Thus the
restriction has the underlying object `adjointCarrier`. Its multiplication
is distinct from the one on $T$.

### From the algebra to a center

[`adjointCarrier_half`](../../CatLib/Models/WZW/SymplecticFour/Extension.lean)
gives $2\,\mathrm{FPdim}(A)=\sqrt{\dim S}$ for this carrier $A$. Hence
$S_A^0$ has global dimension four and charge $\zeta^5$.
The [dimension-four comparison](../../CatLib/FusionCategory/Witt/SpinCharge.lean)
and [diagonal fermion condensation](../../CatLib/Models/Ising/WittClass.lean)
give, in additive Witt notation,

$$
[E]=[S]=[S_A^0]=[I_{21}]=3[I_7],\qquad [I_{21}^\gamma]=[I_7].
$$

Here $I_{21}$ and $I_7$ are explicit Ising models with positive spin twists
$\zeta^5$ and $\zeta^7$. The latter model is defined by conjugating the former
and choosing its positive pivot. Conjugation preserves Witt relations, so
$[D]=3[E^\gamma]-[E]=0$. The Witt center criterion now supplies the fusion
category $C$ of Theorem 2.1. The [Lean proof](Witt.lean) uses the paper's
half-braiding convention throughout.

Equivalently, it suffices to construct *any* nontrivial connected étale
algebra in $E$. [`class_eq_ising_iff_not_anisotropic`](../../CatLib/Models/WZW/SymplecticFour/Anisotropy.lean)
proves this equivalence with the Ising Witt identity. Twist and dimension
bounds force the lift of every such algebra to have the same four summands.

One can also start with a connected commutative extension $B$ of $T$
without proving separability. Let $X$ have label $210$. If a product of
$X$ and any object $Y$ in $B$ has a nonzero vacuum component, then $X$
survives passage to a connected étale quotient of $B$. This quotient
contains $T$ and $X$, so the same dimension argument identifies it with
the required object. [The client example](../../Tests/SymplecticFour.lean)
applies `adjoint_etale_of_product` to this case.

## The order-four cover

For a fusion category $F$, take pivotal pairs whose lift differs from the
balanced comparison by an automorphism of fourth power one.
[Two successive sign choices](../../CatLib/FusionCategory/Sphericalization/QuarterFusion.lean)
give four simple lifts for each simple of $F$. This yields a pivotal fusion
category $P(F)$ of rank $4\,\mathrm{rk}(F)$. A spherical pivot lifts from
$F$. Conversely the square of the lift of the unit with phase $i$ has
spherical dimension one. This forces the two signs of every normalized
lift to have the same projected pivot. [Descent](../../CatLib/FusionCategory/Sphericalization/QuarterDescent.lean)
splits each morphism into its two sign components to obtain naturality
and tensor compatibility on $F$. This proves Theorem 3.1.

Apply Theorem 3.1 to the category $C$ above. A spherical structure on
$P(C)$ would descend to a spherical structure on $C$, contradicting
Theorem 2.1. Thus $P(C)$ proves Corollary 3.2.

## Checking the proofs

```powershell
lake build papers.PivotalAndSpherical results.WZW results.Witt results.Sphericalization
lake env lean Tests/PivotalGaussSums.lean
lake env lean Tests/QuarterCover.lean
lake env lean Tests/WittChargeObstruction.lean
lake env lean Tests/SymplecticFour.lean
```
