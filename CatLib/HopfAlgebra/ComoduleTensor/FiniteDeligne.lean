/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:32:51 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.ExteriorGenerator
public import CatLib.CategoryTheory.Abelian.DeligneGenerators

/-! # The Deligne tensor product for two finite-dimensional coalgebras

For EGNO 1.11.2(iii), use the left regular modules of the two convolution
duals. The exterior object is again regular and the tensor of the two
endomorphism spaces gives its full endomorphism space.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe v u
variable (k A B : Type u) [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]
    [FiniteDimensional k A] [FiniteDimensional k B]

/-- The universal property includes natural transformations and holds for
arbitrary k-linear abelian target categories in the given universes. -/
def finiteDeligne : DeligneTensorProduct.{u,v} k (FiniteRightComodule k A)
    (FiniteRightComodule k B) (FiniteRightComodule k (A ⊗[k] B)) where
  tensor := exteriorBilinear k A B
  universal E _ _ _ := by
    let P := dualRegular k A
    let Q := dualRegular k B
    have p := dualRegular_one k A
    have q := dualRegular_one k B
    have s := p.tensor q
    have : Projective P := p.projective
    have : Projective Q := q.projective
    have : Projective ((exteriorBilinear k A B).obj.obj (P, Q)) := s.projective
    exact DeligneTensorProduct.universal_of_projective_generators (exteriorBilinear k A B)
      P Q p.isSeparator q.isSeparator s.isSeparator (p.mapTensor_bijective q P Q) E

end CatLib.FiniteRightComodule
