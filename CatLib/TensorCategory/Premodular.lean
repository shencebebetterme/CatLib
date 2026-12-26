/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.PremodularTrace
public import CatLib.TensorCategory.Modular.Properties

@[expose] public section
open CatLib
/-! # The S-matrix and the dimensions of a braided fusion category with a twist -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [AdmitsFusion k C]
  (θ : 𝟭 C ≅ 𝟭 C)

section Sum

variable [Fintype (SimpleClass C)]

/-- **The rows of the S-matrix are characters of the fusion rules** (EGNO Proposition 8.13.10,
formula (8.49)): in a braided fusion category over an algebraically closed field with a twist
`θ`, `s_{X,Y} s_{X,Z} = d(X) ∑_W N_{YZ}^W s_{X,W}` for classes `X`, `Y`, `Z` of simple
objects. -/
theorem sMatrix_mul_sMatrix (hθ : IsTwist θ) (x y z : SimpleClass C) :
    sMatrix k θ x y * sMatrix k θ x z =
      ribbonScalarDim k θ x.rep *
        ∑ w : SimpleClass C, (fusionMultiplicity k y.rep z.rep w.rep : k) * sMatrix k θ x w :=
  endScalar_sPairing_mul_endScalar_sPairing k θ hθ x y z

end Sum

/-- **Dimensions of simple objects do not vanish**: in a braided fusion category over an
algebraically closed field, the dimension with respect to any automorphism `θ` of the identity
functor of a simple object is not zero. -/
theorem ribbonScalarDim_ne_zero (X : C) [Simple X] : ribbonScalarDim k θ X ≠ 0 :=
  endScalar_ribbonDim_ne_zero k θ X

section Labels

omit [IsAlgClosed k] [AdmitsFusion k C] in
/-- The S-matrix is symmetric: `s_{X,Y} = s_{Y,X}`. -/
theorem sMatrix_symm (x y : SimpleClass C) : sMatrix k θ x y = sMatrix k θ y x :=
  congrArg (endScalar k) (sPairing_symm θ x.rep y.rep)

omit [IsAlgClosed k] in
/-- The column of the unit class of the S-matrix consists of the dimensions:
`s_{X,𝟙} = d(X)`. -/
theorem sMatrix_unit_right (x : SimpleClass C) :
    sMatrix k θ x (SimpleClass.unit C k) = ribbonScalarDim k θ x.rep :=
  endScalar_sPairing_out_unit_out k θ x

omit [IsAlgClosed k] in
/-- The row of the unit class of the S-matrix consists of the dimensions: `s_{𝟙,X} = d(X)`. -/
theorem sMatrix_unit_left (x : SimpleClass C) :
    sMatrix k θ (SimpleClass.unit C k) x = ribbonScalarDim k θ x.rep := by
  rw [sMatrix_symm, sMatrix_unit_right]

/-- For a twist `θ` on a braided fusion category over an algebraically closed field, the unit
class has dimension `1`. -/
theorem ribbonScalarDim_unit_out (hθ : IsTwist θ) :
    ribbonScalarDim k θ (SimpleClass.unit C k).rep = 1 :=
  endScalar_ribbonDim_unit_out k θ hθ

end Labels

end CatLib.TensorCategory
