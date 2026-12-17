/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:13:00 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GaloisDegrees

/-! # Tensor products of homogeneous bimodules over a central algebra

Move the action on the leftmost factor to the right using the balancing
relation. The second twist follows the first one, giving the inverse of
the product of the two degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory Limits MonoidalCategory CentralMonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
    {A : Mon C} [CentralMonObj A.X] {ρ : G →* End A}

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- The degree of the balanced tensor product is the product of the degrees. -/
theorem IsDegree.tensor (central : IsCentralAction A ρ) {g h : G} {P Q : Bimod A A}
    (hg : IsDegree A ρ g P) (hh : IsDegree A ρ h Q) :
    IsDegree A ρ (g*h) (P.tensorBimod Q) := by
  unfold IsDegree at *
  let p : P.X ⊗ Q.X ⟶ Bimod.TensorBimod.X P Q :=
    coequalizer.π (P.actRight ▷ Q.X) ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft)
  apply (cancel_epi ((tensorLeft A.X).map p)).mp
  change A.X ◁ p ≫ Bimod.TensorBimod.actLeft P Q =
    A.X ◁ p ≫ ((crossing A.X).β (Bimod.TensorBimod.X P Q)).hom ≫
      Bimod.TensorBimod.X P Q ◁ actHom A ρ (g*h)⁻¹ ≫ Bimod.TensorBimod.actRight P Q
  rw [Bimod.TensorBimod.whiskerLeft_π_actLeft, HalfBraiding.naturality_assoc,
    ← whisker_exchange_assoc, Bimod.TensorBimod.π_tensor_id_actRight,
    HalfBraiding.monoidal, hg]
  simp only [comp_whiskerRight, Category.assoc]
  have bal : P.actRight ▷ Q.X ≫ p = ((α_ _ _ _).hom ≫ P.X ◁ Q.actLeft) ≫ p :=
    coequalizer.condition _ _
  rw [bal, Category.assoc, congrArg (fun f => P.X ◁ f ≫ p) hh,
    associator_naturality_middle_assoc, associator_naturality_right_assoc,
    Iso.inv_hom_id_assoc, mul_inv_rev,
    ← actHom_comp]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc, central.central, whiskerLeft_comp, Category.assoc]

end CatLib.GaloisAlgebra
