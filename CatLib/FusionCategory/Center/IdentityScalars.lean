/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:05:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutBasic
public import CatLib.CategoryTheory.Linear.SchurIso
public import CatLib.CategoryTheory.Monoidal.LineScalars

/-! # Restricting tensor automorphisms of the identity to invertible objects

Scalar endomorphisms suffice to evaluate the automorphism on an object.
Naturality gives the character relation along any nonzero fusion channel.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {X Y Z : C}

/-- Evaluation on any object whose endomorphisms are scalar. -/
def scalar (s : TensorIdentityAut C) (h : HasScalarEnd k X) : kˣ :=
  (exists_unit_smul_id h.bijective_algebraMap (asIso (s.app X))).choose

theorem scalar_spec (s : TensorIdentityAut C) (h : HasScalarEnd k X) :
    s.app X = (s.scalar h : k) • 𝟙 X :=
  (exists_unit_smul_id h.bijective_algebraMap (asIso (s.app X))).choose_spec

theorem scalar_mul (s t : TensorIdentityAut C) (h : HasScalarEnd k X) :
    (s * t).scalar h = s.scalar h * t.scalar h := by
  apply Units.ext
  apply h.smul_id_injective
  rw [← scalar_spec,mul_app,s.scalar_spec h,t.scalar_spec h,
    Linear.smul_comp,Category.id_comp,smul_smul,Units.val_mul]

theorem scalar_naturality (s : TensorIdentityAut C) (hx : HasScalarEnd k X)
    (hy : HasScalarEnd k Y) {f : X ⟶ Y} (hf : f ≠ 0) :
    s.scalar hx = s.scalar hy := by
  have e := s.naturality f
  rw [s.scalar_spec hx,s.scalar_spec hy,Linear.comp_smul,Linear.smul_comp,
    Category.comp_id,Category.id_comp] at e
  exact Units.ext (smul_left_injective k hf e.symm)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

theorem tensor_scalars (X Y : C) (a b : k) :
    (a • 𝟙 X) ⊗ₘ (b • 𝟙 Y) = (a * b) • 𝟙 (X ⊗ Y) := by
  simp [tensorHom_def, Linear.comp_smul, smul_smul, mul_comm]

theorem scalar_tensor (s : TensorIdentityAut C) (hx : HasScalarEnd k X)
    (hy : HasScalarEnd k Y) (hz : HasScalarEnd k Z) {f : Z ⟶ X ⊗ Y} (hf : f ≠ 0) :
    s.scalar hz = s.scalar hx * s.scalar hy := by
  have e := s.naturality f
  rw [s.app_tensor,s.scalar_spec hx,s.scalar_spec hy,s.scalar_spec hz,tensor_scalars,
    Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp] at e
  exact Units.ext (smul_left_injective k hf e.symm)

variable (k) [unit : HasScalarEnd k (𝟙_ C)]

theorem scalar_invertible_congr (s : TensorIdentityAut C)
    (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) (e : X ≅ Y) :
    s.scalar (hx.hasScalarEnd unit) = s.scalar (hy.hasScalarEnd unit) :=
  s.scalar_naturality (hx.hasScalarEnd unit) (hy.hasScalarEnd unit) (f := e.hom)
    (fun h => (hx.hasScalarEnd unit).id_ne_zero (by simpa [h] using e.hom_inv_id.symm))

theorem scalar_invertible_tensor (s : TensorIdentityAut C)
    (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    s.scalar ((hx.tensor hy).hasScalarEnd unit) =
      s.scalar (hx.hasScalarEnd unit) * s.scalar (hy.hasScalarEnd unit) :=
  s.scalar_tensor (hx.hasScalarEnd unit) (hy.hasScalarEnd unit)
    ((hx.tensor hy).hasScalarEnd unit) (f := 𝟙 _) ((hx.tensor hy).hasScalarEnd unit).id_ne_zero

/-- Character obtained by evaluating on invertible objects. -/
def restrictUnits : TensorIdentityAut C →* ((Skeleton C)ˣ →* kˣ) :=
  MonoidHom.mk' (fun s => IsTensorInvertible.descend
    (fun {_} hx => s.scalar (hx.hasScalarEnd unit))
    (fun {_ _} => scalar_invertible_congr k s)
    (fun {_ _} => scalar_invertible_tensor k s))
    (fun s t => MonoidHom.ext fun u => scalar_mul s t ((invertibleRepresentative u).hasScalarEnd unit))

theorem restrictUnits_apply (s : TensorIdentityAut C) (hx : IsTensorInvertible X) :
    restrictUnits k s hx.classOf = s.scalar (hx.hasScalarEnd unit) :=
  IsTensorInvertible.descend_apply (fun {_} h => s.scalar (h.hasScalarEnd unit))
    (fun {_ _} => scalar_invertible_congr k s) (fun {_ _} => scalar_invertible_tensor k s) hx

theorem restrictUnits_spec (s : TensorIdentityAut C) (hx : IsTensorInvertible X) :
    s.app X = (restrictUnits k s hx.classOf : k) • 𝟙 X := by
  rw [restrictUnits_apply,s.scalar_spec (hx.hasScalarEnd unit)]

end CatLib.TensorIdentityAut
