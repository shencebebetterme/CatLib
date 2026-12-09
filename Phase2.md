# Algebra objects and module categories

The ambient category for the algebra constructions is monoidal. The finite
semisimple statements below concern finite semisimple linear module categories
over a fusion category over an algebraically closed field of characteristic zero.
We use left actions of the fusion category and right modules over algebra objects.

| Dependency | Mathematical statement |
| --- | --- |
| Algebra objects | A separability section splits multiplication as a bimodule map. A Frobenius comultiplication intertwines both regular actions. In a braided linear category an étale algebra is commutative and separable. It is connected when the space of maps from the unit has dimension one. |
| Algebra objects → modules | Left modules, right modules and bimodules have action-preserving maps. Tensoring on the left acts on right modules. |
| Modules → balanced tensor product | For a right module \(M\) and a left module \(N\), maps \(M\otimes_A N\to T\) correspond naturally to maps \(M\otimes N\to T\) coequalizing the actions. |
| Balanced tensor product → bimodule category | When tensoring on either side preserves the requisite colimits, \(A\)-bimodules form a monoidal category with product \(\otimes_A\) and regular unit \(A\). |
| Separability → semisimplicity | For separable \(A\) in a fusion category, every right \(A\)-module is a finite direct sum of simple modules. The key splitting is the right-linear section of the action from a free module. |
| Module action → internal Homs | The object \([m,n]\) represents \(X\mapsto\operatorname{Hom}(X\triangleright m,n)\). Composition and identity give \([m,m]\) an algebra structure and \([m,n]\) a right action. |
| Internal End → reconstruction | For a generator \(m\) of a finite semisimple module category, \([m,-]\) gives a module equivalence with right modules over \([m,m]\). The direct sum of all simple representatives is such a generator. |
| Balanced tensor product and reconstruction → Morita equivalence | Two algebra objects are linked by mutually inverse bimodules under relative tensor product exactly when their right module categories are equivalent as module categories. |
| Action on simples → dimensions | For a nonzero indecomposable finite semisimple module category, there is a unique positive additive dimension on objects with \(d(X\triangleright m)=\operatorname{FPdim}(X)d(m)\) and \(\sum_{s\text{ simple}}d(s)^2=\operatorname{FPdim}(\mathcal C)\). |

The [algebra and module reader](results/AlgebraObjectsAndModules.lean) collects the Lean
entry points for all nine rows. Several statements hold more generally.

- [Semisimplicity](CatLib/TensorCategory/Module/ModuleSemisimplicity.lean) works over
  any field for a fusion category. The proof also applies to additive right-exact
  separable monads on finite semisimple abelian categories.
- For a linear module category over a multifusion category, the explicit internal Hom is
  \(\bigoplus_s s^{\oplus r_s}\), with \(s\) running over the simple classes of the
  acting category and \(r_s=\dim_k\operatorname{Hom}(s\triangleright m,n)/\dim_k\operatorname{End}(s)\).
  The quotient is exact, and its denominator is one in a split category. Taking \(n=m\)
  gives the carrier of the internal End algebra with multiplication by composition.
  [Internal Hom computation](CatLib/TensorCategory/Module/FusionInternalHom.lean)
- [Reconstruction](CatLib/TensorCategory/Module/Reconstruction.lean) works for
  decomposable finite semisimple module categories as well. The internal Hom
  out of a separator is the underlying functor of the module equivalence.
- [Morita equivalence](CatLib/TensorCategory/Module/AlgebraMorita.lean) uses
  coequalizers and Mathlib's small-colimit preservation assumptions for tensoring
  on both sides. Duals supply these preservation properties in a rigid category.
- [Module dimensions](CatLib/FusionCategory/Dimension/ModuleCategory.lean) use
  indecomposability in terms of action-stable sets of simples. Normalization
  gives a unique dimension function on all objects of a nonzero module category.

For the constructions and the reconstruction theorem see Etingof, Gelaki, Nikshych
and Ostrik, [*Tensor Categories*, Chapter 7](https://math.mit.edu/~etingof/egnobookfinal.pdf).
The convention for connected étale algebras follows Davydov, Müger, Nikshych
and Ostrik, [*The Witt group of non-degenerate braided fusion categories*, Definition 3.1](https://arxiv.org/abs/1009.2117).
