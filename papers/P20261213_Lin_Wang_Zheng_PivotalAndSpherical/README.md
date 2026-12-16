# Pivotal and spherical structures on fusion categories

The [paper](https://hexagonmath.org/pdf/2612.01691v2) is by Hanlin Lin, Yilong Wang and Hao Zheng.
Import `papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Main` and open `CatLib.LinWangZheng`.

| Statement | Lean declaration | Status |
| --- | --- | --- |
| Theorem 1.1 | [`theorem_1_1`](Main.lean) | Proved for both signs and all four dimension products |
| Corollary 1.2 | [`corollary_1_2`](Impl/Obstruction.lean) | Proved |
| Theorem 2.1 | [`theorem_2_1` and `theorem_2_1_exists`](Impl/Symplectic.lean) | Proved, including the center realization for every allowed automorphism |
| Theorem 3.1 | [`theorem_3_1`](Impl/Quarter.lean) | Proved |
| Corollary 3.2 | [`corollary_3_2`](Impl/Symplectic.lean) | Proved |

## The center obstruction

A pivotal structure on $C$ induces one on its center. By Theorem 1.1
the mixed Gauss sum is $\dim C$. The positive square root of the
center dimension is also $\dim C$, since $\dim C>0$ and
$\dim Z(C)=(\dim C)^2$. Transport across a braided equivalence would
therefore give a pivotal structure of charge one on $D$. This proves
[Corollary 1.2](Impl/Obstruction.lean). The [reader](Main.lean)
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

### Constructing the adjoint algebra

[§2 in Lean](Impl/Symplectic.lean) uses the connected étale algebra
[`adjointAlgebra`](../../CatLib/Models/WZW/SymplecticFour/SpinExtension.lean)
on $000\oplus004\oplus210\oplus121$, in Dynkin labels. Its construction
takes place inside $S$. Here is how the multiplication is obtained.

Write $V=100$, $Y=111$ and $q=\exp(\pi i/16)$. The three summands of
$V\otimes V$ are $000,010,200$. Balancing determines the squares of the
braiding eigenvalues. [Closing the crossing](../../CatLib/Models/WZW/SymplecticFour/VectorSpectrum.lean)
determines the signs, giving $-q^{-7},-q^{-1},q$ in that order. If $e$
is the projection to the vacuum, the braiding $c$ therefore satisfies

$$
c-c^{-1}=(q-q^{-1})(1+\dim(V)e).
$$

The six summands of $V\otimes Y$ have labels $011,021,102,120,201,211$.
Put $N=Y^{\oplus 4}$. On the four copies of each summand in $V\otimes N$,
let $s$ act by the corresponding [spin matrix](../../CatLib/Models/WZW/SymplecticFour/Spin.lean).
Lean checks the matrix identities in integer coordinates in the real
subfield of $\mathbb Q(\zeta)$. They give $s^2=1$. On $V\otimes V\otimes N$,
$1\otimes s$ anticommutes with its conjugate by $c\otimes 1$.

To [check the anticommutator](../../CatLib/Models/WZW/SymplecticFour/PathRelation.lean),
fix the final simple label of a length-two path from $Y$ in the vector
fusion graph. Away from $Y$ the paths come in pairs and the vacuum
projection vanishes. For the [six paths returning to $Y$](../../CatLib/Models/WZW/SymplecticFour/ReturningPaths.lean),
the partial trace fixes the weight of the $i$-th intermediate summand
as $\dim(i)/\dim(Y)$. The crossing relation and balancing then determine
the full six-by-six matrix.

The [Clifford operator construction](../../CatLib/FusionCategory/BraidedOperator/Quotient.lean)
takes the coefficients of $(1\otimes s)(c\otimes 1)(1\otimes s)$ in
the internal endomorphism algebra of $N$. They lie in a commutative
subalgebra. Passing to a connected étale quotient $Q$ preserves an extra
copy of $010$ in $V\otimes V\otimes Q$, because $-q^{-2}$ is absent
from the spectrum of $c^2$.

Finally, $J$ centralizes $Q$ since the twist-free labels are closed
under tensoring with $J$. A connected étale quotient of $T\otimes Q$
contains both algebras. It properly extends $T$, since
$V\otimes V\otimes T$ contains only one copy of $010$.
[Twist and dimension bounds](../../CatLib/Models/WZW/SymplecticFour/Anisotropy.lean)
determine the four summands with multiplicity one. Transport along the
resulting isomorphism defines the multiplication on `adjointCarrier`.

The same labels arise from the adjoint conformal embedding
$(\mathfrak{sp}_6)_4\subset(\mathfrak{so}_{21})_1$.
The [positive-root enumeration](../../CatLib/Models/WZW/SymplecticFour/Branching.lean)
checks the branching multiplicities independently. The proof of existence
above uses only the braided category and its fusion and ribbon data.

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
category $C$ of Theorem 2.1. The [Lean proof](Impl/Witt.lean) uses the paper's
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
lake build papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Main results.WZW results.Witt results.Sphericalization
lake env lean Tests/PivotalGaussSums.lean
lake env lean Tests/QuarterCover.lean
lake env lean Tests/WittChargeObstruction.lean
lake env lean Tests/SymplecticFour.lean
```
