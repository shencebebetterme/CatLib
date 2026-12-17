/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:12:26 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.AnnulusMatrices
public import CatLib.Models.WZW.ExceptionalFour.AnnulusTrace
public import CatLib.Models.WZW.ExceptionalFour.Spectrum

/-! # The G₂ annular braid representation on the actual category -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000

open MonoidalLinear MonoidalPreadditive BraidedCategory
open Category Preadditive

theorem attach_scale (a : ℂ) (f : V ⊗ V ⟶ V ⊗ V) :
    attach (a • f) = a • attach f := by
  rw [attach,attach,smul_whiskerRight,Linear.smul_comp,Linear.comp_smul]

theorem attach_add (f g : V ⊗ V ⟶ V ⊗ V) :
    attach (f + g) = attach f + attach g := by
  simp [attach,add_comp,comp_add]

theorem attach_sub (f g : V ⊗ V ⟶ V ⊗ V) :
    attach (f - g) = attach f - attach g := by
  have h : (f-g) ▷ Y = f ▷ Y - g ▷ Y := (tensorRight Y).map_sub
  simp [attach,h,sub_comp,comp_sub]

theorem skein_W : C.hom - q^2 • C.inv =
    (q^2-1) • 𝟙 W + skein e0 • E0 + skein e1 • E1 := by
  have h := congrArg attach skein_V
  have e : attach (𝟙 _) = 𝟙 W := by simp [attach]
  rw [attach_sub,attach_scale,attach_add,attach_add,attach_scale,e,attach_scale,attach_scale] at h
  exact h

theorem C_E1 : C.hom ≫ E1 = e1 • E1 := by
  rw [E1,← attach_scale,← middle_eigen,← attach_comp]
  rfl

theorem mat_rel (a : Target) (i j : Path) :
    mat a C.hom i j - q^2 * mat a C.inv i j =
      (if i = j ∧ active a i then q^2 - 1 else 0) +
        skein e0 * mat a E0 i j + skein e1 * mat a E1 i j := by
  have e := congrArg (mat a) skein_W
  simp only [mat_sub,mat_add,mat_scale] at e
  have h := congrArg (fun f => f i j) e
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,mat_id] at h
  simpa only [mul_ite,mul_one,mul_zero] using h

/-- The categorical path matrices meet the finite annular crossing equations. -/
def crossingData : Annulus where
  C := fun a => mat a C.hom
  Ci := fun a => mat a C.inv
  P0 := fun a => mat a E0
  P1 := fun a => mat a E1
  supp := fun a => mat_supported a C.hom
  supp0 := fun a => mat_supported a E0
  supp1 := fun a => mat_supported a E1
  inv := mat_inverse
  mul := fun a i j => by rw [← mat_comp,Iso.hom_inv_id,mat_id]
  rel := mat_rel
  eigen := fun a => by rw [← mat_comp,C_E1,mat_scale]
  rank0 := mat_E0_minor
  rank1 := mat_E1_minor
  zero0 := mat_E0_zero
  zero1 := mat_E1_zero
  orth := by rw [← mat_comp,E1_E0,mat_zero]
  trace0 := trace0
  trace1 := trace1
  symm := fun i j => mat_symm i j (trace0 i) (sandwich_symm i j)

end CatLib.WZW.ExceptionalFour
