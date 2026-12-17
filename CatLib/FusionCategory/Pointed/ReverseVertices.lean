/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:09:42 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.VertexReconstruction
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.GroupTheory.EnvelopingCocycle

/-! # Associator on the inverse-degree lines of the reversed tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite TwoCategory.Pointed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω h
local notation "L" => basis h

private theorem vertex_assoc_inv (a b c d e f : G)
    (ab : a*b = d) (bc : b*c = e) (ae : a*e = f) (dc : d*c = f) :
    vertex h a e ae ≫ L a ◁ vertex h b c bc ≫ (α_ (L a) (L b) (L c)).inv =
      ((ω a b c)⁻¹ : kˣ).val • (vertex h d c dc ≫ vertex h a b ab ▷ L c) := by
  subst d e f
  apply (cancel_mono (α_ (L a) (L b) (L c)).hom).mp
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Linear.smul_comp,
    Category.assoc,vertex_assoc,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

abbrev inverseLine (x : G) : (T)ᴹᵒᵖ := mop (L x⁻¹)

local notation "Y" => inverseLine h

def inverseVertex (a b : G) {d : G} (p : a*b = d) : Y d ≅ Y a ⊗ Y b :=
  (unmopEquiv T).inverse.mapIso
    (asIso (vertex h b⁻¹ a⁻¹ (show b⁻¹*a⁻¹ = d⁻¹ by rw [← p,mul_inv_rev])))

theorem inverseVertex_assoc (a b c : G) :
    (inverseVertex h (a*b) c rfl).hom ≫ (inverseVertex h a b rfl).hom ▷ Y c ≫
        (α_ (Y a) (Y b) (Y c)).hom =
      ((ω c⁻¹ b⁻¹ a⁻¹)⁻¹ : kˣ).val •
        ((inverseVertex h a (b*c) (mul_assoc a b c).symm).hom ≫ Y a ◁ (inverseVertex h b c rfl).hom) := by
  apply Quiver.Hom.unmop_inj
  exact vertex_assoc_inv h c⁻¹ b⁻¹ a⁻¹ (b*c)⁻¹ (a*b)⁻¹ (a*b*c)⁻¹
    (mul_inv_rev b c).symm (mul_inv_rev a b).symm (mul_inv_rev (a*b) c).symm
    (by rw [mul_assoc a b c, mul_inv_rev a (b*c)])

end CatLib.TwistedGradedVec
