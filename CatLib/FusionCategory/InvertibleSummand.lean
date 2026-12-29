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
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) {J : C}
    (inv : IsTensorInvertible J) {j : J ⟶ A} (hj : j ≠ 0)
include ha inv hj

/-- The free extension of a nonzero map from an invertible object is an
isomorphism onto the regular module. -/
theorem isIso_free_invertible_summand :
    letI := ha.1.1
    let T := rightModuleMonad A
    IsIso (FusionCenter.adjointHomLinearEquiv k T.adj J (𝟙_ (RightModules A)) j) := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let T := rightModuleMonad A
  let N := 𝟙_ (RightModules A)
  let : Simple N := FusionCategory.simpleUnit k
  let : Simple (T.free.obj J) := (inv.map T.free).simple
  let e := FusionCenter.adjointHomLinearEquiv k T.adj J N
  have nz : e j ≠ 0 := e.map_ne_zero_iff.mpr hj
  exact isIso_of_hom_simple nz

/-- Left multiplication by an invertible summand is an isomorphism. -/
theorem isIso_mul_invertible_summand : IsIso (j ▷ A ≫ μ[A]) := by
  let := ha.1.1
  let T := rightModuleMonad A
  let e := FusionCenter.adjointHomLinearEquiv k T.adj J (𝟙_ (RightModules A))
  let : IsIso (e j) := ha.isIso_free_invertible_summand inv hj
  have iso := T.forget.map_isIso (e j)
  change IsIso (((T.adj.homEquiv J (𝟙_ (RightModules A))).symm j).f) at iso
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv] at iso
  exact iso

/-- Multiplication does not annihilate any nonzero map tensored on the
left by an invertible summand. -/
theorem mul_ne_zero_of_invertible_summand {X : C} {i : X ⟶ A} (hi : i ≠ 0) :
    (j ⊗ₘ i) ≫ μ[A] ≠ 0 := by
  let := ha.isIso_mul_invertible_summand inv hj
  let := inv.isEquivalence_tensorLeft
  rw [tensorHom_def', Category.assoc]
  intro h
  apply hi
  apply (tensorLeft J).map_injective
  rw [Functor.map_zero]
  exact (cancel_mono (j ▷ A ≫ μ[A])).mp (h.trans Limits.zero_comp.symm)

/-- The self-braiding on every invertible summand is the identity, without
a choice of ribbon structure or a positivity hypothesis. -/
theorem self_of_invertible_summand : (β_ J J).hom = 𝟙 _ := by
  let := ha.1.1
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (J ⊗ J) := (inv.tensor inv).simple
  let := mono_of_nonzero_from_simple (ha.mul_ne_zero_of_invertible_summand inv hj hj)
  apply (cancel_mono ((j ⊗ₘ j) ≫ μ[A])).mp
  rw [Category.id_comp, ← Category.assoc, ← BraidedCategory.braiding_naturality, Category.assoc,
    IsCommMonObj.mul_comm]

/-- Tensoring the carrier by an invertible summand preserves it. -/
theorem tensor_invertible_summand : Nonempty (J ⊗ A ≅ A) := by
  let := ha.isIso_mul_invertible_summand inv hj
  exact ⟨asIso (j ▷ A ≫ μ[A])⟩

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
