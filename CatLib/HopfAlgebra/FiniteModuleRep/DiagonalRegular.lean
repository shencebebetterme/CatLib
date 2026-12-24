/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:32:23 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalUnit
public import CatLib.CategoryTheory.Homological.Relative.CoverSummand

/-! # Inducing the trivial module gives the regular bimodule
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "L" => regular k H
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "F₀" => induce k H
local notation "F" => induction k H
local notation "a₀" => adjunction k H
local notation "J" => FiniteModuleRep.unit k H
local notation "I" => FiniteModuleRep.unit k (B)
local notation "I₀" => CategoryTheory.Functor.obj (U) (I)
local notation "A" => regularBimodule k H
local notation "Q" => (restrict k (l₀))
local notation "𝜀" => counit (R := k)

theorem invariant_extension :
    extension k H (I₀) (A) (invariant k H) = (TensorProduct.rid k H).toLinearMap := by
  apply TensorProduct.ext'
  intro a c
  change k at c
  rw [extension_tmul]
  change (A).ρ (a ⊗ₜ[k] 1) (c • (1 : H)) = c • a
  rw [map_smul, regularBimodule_tmul, antipode_one, mul_one, mul_one]

/-- The free module on the restriction of the tensor unit. -/
def regularIso : (F).obj (I₀) ≅ A :=
  isoMk (X := (F).obj (I₀)) (Y := A) (TensorProduct.rid k H).toModuleIso (by
    intro b z
    change (TensorProduct.rid k H).toLinearMap ((F₀ (I₀)).ρ b z) =
      (A).ρ b ((TensorProduct.rid k H).toLinearMap z)
    rw [← invariant_extension]
    exact (extend k H (I₀) (A) (invariant k H)).comm b z)

local notation "i₀" => regularIso k H

/-- The counit viewed as a map from the regular bimodule. -/
def augmentation : A ⟶ I := (i₀).inv ≫ (a₀).counit.app (I)

theorem augmentation_apply (x : H) :
    (augmentation k H).hom.hom x = 𝜀 x := by
  change 𝜀 (x ⊗ₜ[k] (1 : H)) * (1 : k) = 𝜀 x
  rw [TensorProduct.counit_tmul, Bialgebra.counit_one, one_smul, mul_one]

theorem regular_projective : IsProjectiveRelativeTo (U) (A) :=
  (Bar.projective_free (a₀) (I₀)).of_iso (i₀)

theorem augmentation_split : IsSplitEpi ((U).map (augmentation k H)) := by
  refine IsSplitEpi.mk' ⟨(a₀).unit.app (I₀) ≫ (U).map (i₀).hom, ?_⟩
  rw [assoc, ← CategoryTheory.Functor.map_comp, augmentation, Iso.hom_inv_id_assoc]
  exact (a₀).right_triangle_components (I)

/-- The left action alone is the ordinary regular representation. -/
def leftIso : (Q).obj (A) ≅ L :=
  isoMk (X := (Q).obj (A)) (Y := L) (Iso.refl (ModuleCat.of k H)) (by
    intro a x
    change H at x
    change (A).ρ (a ⊗ₜ[k] 1) x = a * (x : H)
    rw [regularBimodule_tmul, antipode_one, mul_one])

end Diagonal

end CatLib.FiniteModuleRep
