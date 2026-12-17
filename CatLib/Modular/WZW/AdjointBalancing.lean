/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:50:17 +08:00
-/
module

public import CatLib.Modular.WZW.LongestTwist

/-! # The balancing scalar on a highest tensor line

Even if the product is not semisimple, its pure highest tensor is an
eigenvector for the twist. The root factors fix it in both orders.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k) (a b : Weight t k)
local notation "A" => h.line a
local notation "B" => h.line b
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector

theorem braiding_tensor_top :
    (β_ (A) (B)).hom.hom.hom.val.hom.hom (z) =
      t.cartanPhase k a.integralLabel b.integralLabel •
        (b.alcoveVector ⊗ₜ[ℂ] a.alcoveVector) :=
  (h.braiding_highest (X := h.line a) a.alcoveVector_highest (h.line b) b.alcoveVector).trans
    (t.cartanSwap_homogeneous k (X := a.alcoveModule) (Y := b.alcoveModule)
      a.alcoveVector_highest.support b.alcoveVector_highest.support)

theorem balancing_tensor_top :
    (h.balancing.θ.hom.app ((A) ⊗ (B))).hom.hom.val.hom.hom (z) =
      ((a.twist * b.twist) * (t.cartanPhase k a.integralLabel b.integralLabel *
        t.cartanPhase k b.integralLabel a.integralLabel)) • (z) := by
  have e : h.balancing.θ.hom.app ((A) ⊗ (B)) =
      (a.twist * b.twist) • (doubleBraiding (A) (B)).hom := by
    rw [h.balancing.tensor,h.line_twist,h.line_twist,MonoidalCategory.tensorHom_def]
    simp [smul_smul,mul_comm]
  rw [e]
  change (a.twist * b.twist) •
    (β_ (B) (A)).hom.hom.hom.val.hom.hom ((β_ (A) (B)).hom.hom.hom.val.hom.hom (z)) = _
  rw [h.braiding_tensor_top,map_smul,h.braiding_tensor_top,smul_smul,smul_smul,mul_assoc]

/-- The scalar also holds on any nonvanishing projection of the highest
tensor to a summand. -/
theorem balancing_projected_top {U : h.Modules} (p : (A) ⊗ (B) ⟶ U) :
    (h.balancing.θ.hom.app U).hom.hom.val.hom.hom (p.hom.hom.val.hom.hom (z)) =
      ((a.twist * b.twist) * (t.cartanPhase k a.integralLabel b.integralLabel *
        t.cartanPhase k b.integralLabel a.integralLabel)) • (p.hom.hom.val.hom.hom (z)) := by
  have e : p ≫ h.balancing.θ.hom.app U = h.balancing.θ.hom.app ((A) ⊗ (B)) ≫ p :=
    h.balancing.θ.hom.naturality p
  exact (congrArg (fun f : (A) ⊗ (B) ⟶ U => f.hom.hom.val.hom.hom (z)) e).trans
    ((congrArg p.hom.hom.val.hom.hom (h.balancing_tensor_top a b)).trans (map_smul _ _ _))

end CatLib.WZW.DynkinType.LongestAction
