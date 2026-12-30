/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:16:40 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Forms.Channel

/-! # Changing the normalization of a form

Changing the forms at the endpoints of a channel changes its adjoint
coefficient by their ratio. This permits a common choice of scales on
a fusion graph before one proves positivity of the remaining edges.
-/

@[expose] public section
noncomputable section
namespace CatLib.ContravariantTensor
open CategoryTheory Category Limits MonoidalCategory MonoidalLinear
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (D : ContravariantTensor C)
  {X Y : C}

/-- Multiply a nondegenerate form by a nonzero scalar. -/
def scale (a : ℂˣ) (p : D.Form X) : D.Form X where
  hom := (a : ℂ) • p.hom
  inv := ((a : ℂ)⁻¹) • p.inv
  hom_inv_id := by
    rw [Linear.smul_comp,Linear.comp_smul,smul_smul,mul_inv_cancel₀ a.ne_zero,
      one_smul,Iso.hom_inv_id]
  inv_hom_id := by
    rw [Linear.smul_comp,Linear.comp_smul,smul_smul,inv_mul_cancel₀ a.ne_zero,
      one_smul,Iso.inv_hom_id]

@[simp] theorem scale_one (p : D.Form X) : D.scale 1 p = p := by
  ext
  simp [scale]

theorem adj_scale (a b : ℂˣ) (p : D.Form X) (q : D.Form Y) (f : X ⟶ Y) :
    D.adj (D.scale a p) (D.scale b q) f = ((b : ℂ) * (a : ℂ)⁻¹) • D.adj p q f := by
  simp only [adj,scale,Linear.smul_comp,Linear.comp_smul,smul_smul,mul_comm]

theorem tensor_scale (a b : ℂˣ) (p : D.Form X) (q : D.Form Y) :
    D.tensor (D.scale a p) (D.scale b q) = D.scale (a*b) (D.tensor p q) := by
  apply Iso.ext
  rw [tensor_hom]
  change (((a : ℂ) • p.hom) ⊗ₘ ((b : ℂ) • q.hom)) ≫ _ = ((↑(a*b)) : ℂ) • _
  rw [tensorHom_def,smul_whiskerRight,whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,
    smul_smul,Linear.smul_comp,Units.val_mul,tensor_hom,tensorHom_def]

variable {D} {p : D.Form X} {q : D.Form Y} {c : ℂˣ}

/-- The indicated change of scales makes this channel isometric. -/
theorem Channel.rescale (v : D.Channel p q c) (a b : ℂˣ) (h : b * c = a) :
    D.Isometric (D.scale a p) (D.scale b q) := by
  subst a
  refine ⟨{ toRetract := v.toRetract
            adj_i := ?_
            adj_r := ?_ }⟩
  · rw [D.adj_scale,v.adj_i,smul_smul,Units.val_mul,Units.val_one,one_smul]
    rw [mul_right_comm,mul_inv_cancel₀ (mul_ne_zero b.ne_zero c.ne_zero),one_smul]
  · rw [D.adj_scale,v.adj_r,smul_smul,Units.val_mul,Units.val_one,inv_one,one_smul]
    rw [mul_right_comm,mul_assoc (b : ℂ) _ (_⁻¹),mul_inv_cancel₀ c.ne_zero,mul_one,
      mul_inv_cancel₀ b.ne_zero,one_smul]

end CatLib.ContravariantTensor
