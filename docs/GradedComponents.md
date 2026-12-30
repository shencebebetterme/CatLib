# Computing with graded components

[Lean reader](../results/FusionSubcategoriesAndGradings.lean) ·
[Tensor products](../Tests/GradingConvolution.lean) ·
[Change of grading](../Tests/GradedComponentsTransport.lean) ·
[Object supports](../Tests/ObjectDegrees.lean)

Suppose $X$ and $Y$ each have several homogeneous summands. Which pairs
contribute to the neutral part of $X \otimes Y^*$? Each degree of $X$
pairs with the **same** degree of $Y$. If the whole product is neutral
and neither factor is zero, both factors must be homogeneous of one
common degree.

Let $C$ be a fusion category over an algebraically closed field $k$,
with a grading $\gamma$ by a group $G$. We use right duals for $Y^*$.
The formulas below allow infinite and noncommutative grading groups.
In Lean, fix a `Fintype (SimpleClass C)` to index the simple classes.
The finite subgroup $S=\operatorname{supp}(\gamma)$ consists of the
degrees attained on those classes.

## Three ways to read a component

| If you need | Lean expression | What it records |
|---|---|---|
| An endomorphism | `(γ.degreeProjector g).app X` | Identity on the simples of degree $g$, zero on the others |
| A summand | `(γ.homogeneousPart g X).obj` | The object $X_g$ with inclusion `(γ.homogeneousPart g X).ι` |
| The degrees present | `γ.objectDegrees X` | The set of $g$ with $\operatorname{FPdim}(X_g)>0$ |

The [support criterion](../CatLib/FusionCategory/Grading/ObjectDegrees.lean)
`component_iff_objectDegrees` reads $X\in C_g$ precisely when the
support of $X$ is contained in $\{g\}$. Containment matters for the
zero object, which belongs to every component and has empty support.

## Tensor products and duals

Write $p_g^X$ for the degree projector. For a homogeneous $X$ of degree
$a$, the projector on $X\otimes Y$ is $1_X\otimes p_{a^{-1}g}^Y$.
For a homogeneous $Y$ of degree $b$, it is $p_{gb^{-1}}^X\otimes 1_Y$.
Keeping track of the side of multiplication gives the general
[convolution identity](../CatLib/FusionCategory/Grading/TensorProjector.lean)

$$
p_g^{X\otimes Y}=\sum_{a\in S} p_a^X\otimes p_{a^{-1}g}^Y.
$$

Splitting these orthogonal projections gives a
[natural isomorphism](../CatLib/FusionCategory/Grading/TensorParts.lean)
`γ.homogeneousPartTensorIso g X Y`

$$
(X\otimes Y)_g \cong
\bigoplus_{a\in S} X_a\otimes Y_{a^{-1}g}.
$$

Its composite with the map assembled from the two summand inclusions
is the inclusion of $(X\otimes Y)_g$. Use
`homogeneousPartTensorIso_hom_ι` for this equality and
`homogeneousPartTensorIso_naturality` to move morphisms across the isomorphism.
To sum over $S$ in Lean, install `letI := Fintype.ofFinite γ.support`.

Taking Frobenius–Perron dimensions turns the direct sum into a sum
of nonnegative products. Each pair of nonzero terms contributes
positively, so the support of a tensor product is the ordered product
of the two supports. For any exact pairing, the two supports are inverse
sets by `objectDegrees_pairing`. This works without choosing a pivotal
structure.

Here is a proof of the neutral-product test. It also covers the case
where one factor is zero.

```lean
import CatLib.FusionCategory.Grading.ObjectDegrees

open CategoryTheory MonoidalCategory CatLib
open scoped Classical Pointwise

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G]
  [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]

example (γ : FusionGrading k C G) (X Y : C) :
    γ.component k C 1 (X ⊗ Yᘁ) ↔
      ∀ a ∈ γ.objectDegrees X, ∀ b ∈ γ.objectDegrees Y, a = b := by
  rw [γ.component_iff_objectDegrees, γ.objectDegrees_tensor, γ.objectDegrees_rightDual]
  constructor
  · intro h a ha b hb
    apply mul_inv_eq_one.mp
    exact h (Set.mul_mem_mul ha (by rw [Set.mem_inv, inv_inv]; exact hb))
  · rintro h _ ⟨a, ha, b, hb, rfl⟩
    change a * b = 1
    rw [h a ha b⁻¹ hb, inv_mul_cancel]
```

## Transport through a functor

Give $D$ a grading $\delta$ by $G$ over another algebraically closed
field. For an additive functor $F:C\to D$, checking that each simple
$i$ maps into $D_{\gamma(i)}$ is equivalent to checking
$p_g^{F(X)}=F(p_g^X)$ for every $X$ and $g$.
Use [`δ.degreeProjector_map_iff γ F`](../CatLib/FusionCategory/Grading/DegreeProjector.lean).
The image of $i$ is allowed to decompose.

If $F$ is also strong monoidal, the same criterion is equivalent to

$$
\operatorname{FPdim}((F X)_g)=\operatorname{FPdim}(X_g)
\qquad\text{for every }X,g.
$$

The [dimension test](../CatLib/FusionCategory/Grading/PulledComponents.lean)
requires no identification of the fields or linearity of $F$.
For a tensor equivalence, [`γ.transport`](../CatLib/FusionCategory/Grading/ComponentTransport.lean)
gives the unique grading on $D$ satisfying the test. The equivalence
restricts to each pair of components. Only the neutral component carries
the inherited monoidal structure in this construction.

For a homomorphism $q:G\to H$, use `γ.coarsen q`. The projector at
$h$ is the sum over $a\in S$ with $q(a)=h$. If $F$ sends each simple
$i$ into degree $q(\gamma(i))$, the [fiber comparison](../CatLib/FusionCategory/Grading/FiberParts.lean)
`fiberPartIso` identifies $F(\bigoplus_{q(a)=h} X_a)$ with $(F X)_h$.
The [worked examples](../Tests/GradedProjection.lean) also compare these
projections along an adjunction.

## A use in condensation

Assume $C$ is braided and $A$ is a connected étale algebra. Its
[degree support](../CatLib/FusionCategory/Grading/EtaleDegrees.lean)
$K$ is a finite subgroup. All supported summands have the same
Frobenius–Perron dimension, so
$\operatorname{FPdim}(A)=|K|\operatorname{FPdim}(A_1)$.
If $K$ is normal in $G$, as it is for a faithful grading, the category
of all right $A$-modules has a grading by $G/K$.

The [free-module functor on neutral components](../CatLib/FusionCategory/Grading/EtaleNeutralFunctor.lean)
is dominant and strong monoidal. The ratio of the source and target
Frobenius–Perron dimensions is exactly $\operatorname{FPdim}(A_1)$.
It is an equivalence precisely when $A_1\cong\mathbf{1}$.
