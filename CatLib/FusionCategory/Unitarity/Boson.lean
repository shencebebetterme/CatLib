/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:35:32 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Deligne.Binary
public import CatLib.TensorCategory.Condensation.OrderTwo
public import CatLib.FusionCategory.BosonAlgebra

/-! # Normalized commutative Q-systems for bosons -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace BosonAlgebra
open CStarCategory Limits BraidedCategory MonObj
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [UnitaryFusionCategory C] [BraidedCategory C] {J : C}

/-- The multiplication is transported to a normalized basis on the same
biproduct. Neither a unitary identification of the square nor an orthogonal
choice of biproduct is needed as input. -/
theorem normalized (e : J ⊗ J ≅ 𝟙_ C) (boson : (β_ J J).hom = 𝟙 _) :
    ∃ _m : MonObj (𝟙_ C ⊞ J), IsCommMonObj (𝟙_ C ⊞ J) ∧ IsNormalizedQSystem (𝟙_ C ⊞ J) := by
  obtain ⟨s,total⟩ := binary_normalization (𝟙_ C) J
  let a := algebra (phase e) boson
  let b := MonObj.ofIso s
  have m : μ[𝟙_ C ⊞ J] = (s.inv ⊗ₘ s.inv) ≫ product (phase e) ≫ s.hom := rfl
  refine ⟨b,⟨?_⟩,UnitaryMultiplication.order_two (biprod.inr ≫ s.hom) _ (phase_unitary e)
    ?_ total⟩
  · rw [m,← braiding_naturality_assoc,← Category.assoc (β_ _ _).hom,product_comm _ boson]
  · rw [m,tensorHom_comp_tensorHom_assoc,Category.assoc biprod.inr s.hom,Iso.hom_inv_id,Category.comp_id,
      ← Category.assoc (biprod.inr ⊗ₘ biprod.inr),product_11,Category.assoc]
    rfl

theorem normalized_etale (e : J ⊗ J ≅ 𝟙_ C) (boson : (β_ J J).hom = 𝟙 _)
    [Simple J] (hne : ¬ Nonempty (J ≅ 𝟙_ C)) :
    ∃ _m : MonObj (𝟙_ C ⊞ J),
      IsConnectedEtaleAlgebraObject ℂ (𝟙_ C ⊞ J) ∧ IsNormalizedQSystem (𝟙_ C ⊞ J) := by
  obtain ⟨m,c,q⟩ := normalized e boson
  exact ⟨m,q.connectedEtale ℂ (connected hne),q⟩

end BosonAlgebra
end CatLib
