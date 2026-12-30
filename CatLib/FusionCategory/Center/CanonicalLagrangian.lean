/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:37:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.CanonicalAlgebra
public import CatLib.FusionCategory.Center.MaschkeConverse
public import CatLib.FusionCategory.FrobeniusSeparability
public import CatLib.FusionCategory.Dimension.Condensation

/-! # The canonical Lagrangian algebra of a Drinfeld center

For a fusion category `B` over an algebraically closed field with fusion
center, the algebra `L = I_B(𝟙)` in `Z(B)` is connected étale and satisfies
`FPdim(L)² = FPdim(Z(B))`. The regular `L`-module corresponds to the simple
unit of `B`, and the Drinfeld trace of `L` is the nonzero global dimension of
`B`. See Davydov–Müger–Nikshych–Ostrik, *The Witt group of non-degenerate
braided fusion categories*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
variable (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B] [FusionCategory k B]
local notation "L" => canonicalAlgebra k B

/-- Under `B ≃ Z(B)_L`, the simple unit of `B` corresponds to the regular module `L_L`. -/
theorem canonicalAlgebra_simple_regular : Simple (RightModules.regular (L).X) := by
  let E := canonicalAlgebraModules k B
  let : Simple (𝟙_ B) := FusionCategory.simpleUnit k
  let : Simple (E.toFunctor.obj (𝟙_ B)) := simple_obj E.toFunctor (𝟙_ B)
  let h := TensorFunctor.unitInternalHom (FusionCategory.centralInductionAdjunction k B)
  let e : E.toFunctor.obj (𝟙_ B) ≅ RightModules.regular (L).X := ModuleInternalHom.comparisonGeneratorIso h
  exact Simple.of_iso e.symm

section
variable [IsFusionCategory k (Center B)]

/-- Multiplication `L ⊗ L → L` has a section as an `L`-bimodule map in `Z(B)`. -/
theorem canonicalAlgebra_separable_of_isFusion : IsSeparableAlgebraObject (L).X := by
  let := FusionCategory.ofExisting k (Center B)
  let : IsCommMonObj (L).X := inferInstanceAs
    (IsCommMonObj (TensorFunctor.inducedUnitAlgebra (FusionCategory.centralInductionAdjunction k B)).X)
  let := canonicalAlgebra_simple_regular k B
  apply FrobeniusPairing.separable_of_drinfeldTrace k L
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  let s := simpleDoubleDualIso (C := B) k
  exact inductionUnit_trace_ne_zero k s (categoricalDimOfIso_ne_zero_of_center k s)

/-- The canonical algebra of the center is Lagrangian:
it is connected étale and `FPdim(I(𝟙))² = FPdim(Z(B))`. -/
theorem canonicalAlgebra_lagrangian_of_isFusion :
    letI := FusionCategory.ofExisting k (Center B)
    IsLagrangianAlgebra k (L).X := by
  let := FusionCategory.ofExisting k (Center B)
  exact ⟨⟨⟨inferInstanceAs (IsCommMonObj (TensorFunctor.inducedUnitAlgebra
    (FusionCategory.centralInductionAdjunction k B)).X), canonicalAlgebra_separable_of_isFusion k B⟩,
    canonicalAlgebra_connected k B⟩, canonicalAlgebra_dimension_of_isFusion k B⟩
end

variable [CharZero k]

theorem canonicalAlgebra_separable : IsSeparableAlgebraObject (L).X := by
  let := FusionCategory.center k B
  exact canonicalAlgebra_separable_of_isFusion k B

theorem canonicalAlgebra_lagrangian :
    letI := FusionCategory.center k B
    IsLagrangianAlgebra k (L).X := by
  let := FusionCategory.center k B
  exact canonicalAlgebra_lagrangian_of_isFusion k B

end CatLib.FusionCenter
