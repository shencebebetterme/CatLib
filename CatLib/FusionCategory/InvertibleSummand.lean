/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:38:17 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.TensorCategory.Condensation.FreeTensor

/-! # Invertible summands of connected étale algebras

Free induction of an invertible summand is a simple module admitting a
nonzero morphism to the regular module. The resulting isomorphism forces
the multiplicities of the algebra to be constant on the invertible's orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) {J : C}
    (inv : IsTensorInvertible J) {j : J ⟶ A} (hj : j ≠ 0)
include ha inv hj

/-- Tensoring the carrier by an invertible summand preserves it. -/
theorem tensor_invertible_summand : Nonempty (J ⊗ A ≅ A) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let T := rightModuleMonad A
  let N := 𝟙_ (RightModules A)
  let : Simple N := FusionCategory.simpleUnit k
  let : Simple (T.free.obj J) := (inv.map T.free).simple
  let e := FusionCenter.adjointHomLinearEquiv k T.adj J N
  have nz : e j ≠ 0 := e.map_ne_zero_iff.mpr hj
  let := isIso_of_hom_simple nz
  exact ⟨T.forget.mapIso (asIso (e j))⟩

/-- The multiplicity of `X` equals that of any object isomorphic to `J ⊗ X`. -/
theorem finrank_invertible_summand {X Y : C} (e : J ⊗ X ≅ Y) :
    Module.finrank k (X ⟶ A) = Module.finrank k (Y ⟶ A) := by
  let := inv.isEquivalence_tensorLeft
  let F := tensorLeft J
  let u := LinearEquiv.ofBijective (F.mapLinearMap k (X := X) (Y := A))
    ⟨F.map_injective, F.map_surjective⟩
  exact u.finrank_eq.trans
    (Linear.homCongr k e (ha.tensor_invertible_summand inv hj).some).finrank_eq

end CatLib.IsConnectedEtaleAlgebraObject
