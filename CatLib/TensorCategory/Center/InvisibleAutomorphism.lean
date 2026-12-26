/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:33:55 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransparentObstruction
public import CatLib.FusionCategory.Center.IdentityAutBasic
public import CatLib.TensorCategory.Center.EndHalfBraiding
public import CatLib.HopfAlgebra.YetterDrinfeld.TensorCategory

/-! # Tensor automorphisms undetected by the center

A tensor automorphism of the identity twists the half-braiding on the
unit. If the automorphism fixes the underlying object of every central
object, this new lift of the unit is transparent. A nonidentity such
automorphism therefore obstructs factorizability of the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut

open CategoryTheory MonoidalCategory FusionCenter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000

variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- The new half-braiding agrees with the inverse crossing whenever the
automorphism fixes the underlying object. -/
theorem centralUnit_transparent (s : TensorIdentityAut D) (Y : Center D)
    (h : s.app Y.1 = 𝟙 _) :
    (β_ s.centralUnit Y).hom = (β_ Y s.centralUnit).inv := by
  apply (cancel_mono (β_ Y s.centralUnit).hom).mp
  rw [Iso.inv_hom_id]
  apply Center.ext
  change ((𝟙_ D) ◁ s.app Y.1 ≫ (λ_ Y.1).hom ≫ (ρ_ Y.1).inv) ≫
    (Y.2.β (𝟙_ D)).hom = 𝟙 _
  rw [h, whiskerLeft_id, Category.id_comp, HalfBraiding.β_unit_hom]
  simp

section Tensor
variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C]

/-- No nonzero intertwiner can connect distinct central lifts of the unit.
Here the target is the untwisted lift. -/
theorem centralUnit_hom_zero (s : TensorIdentityAut C)
    (X : C) (hx : s.app X ≠ 𝟙 X) (f : s.centralUnit ⟶ 𝟙_ (Center C)) : f = 0 := by
  obtain ⟨c, hc⟩ := (IsTensorCategory.unit_scalars (k := k) (C := C)).surjective (End.of f.f)
  let v : 𝟙_ C ⟶ 𝟙_ C := f.f
  have hv : v = c • 𝟙 (𝟙_ C) := congrArg CategoryTheory.End.asHom hc.symm
  by_cases h : c = 0
  · apply Center.ext
    change v = 0
    rw [hv, h, zero_smul]
  exfalso
  apply hx
  let u := (λ_ X).hom ≫ (ρ_ X).inv
  have comm : v ▷ X ≫ u = ((𝟙_ C) ◁ s.app X ≫ u) ≫ X ◁ v := f.comm X
  rw [hv] at comm
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id] at comm
  let := (isTensorInvertible_unit (C := C)).isEquivalence_tensorLeft
  apply (tensorLeft (𝟙_ C)).map_injective
  change (𝟙_ C) ◁ s.app X = (𝟙_ C) ◁ 𝟙 X
  apply (cancel_mono u).mp
  rw [whiskerLeft_id, Category.id_comp]
  exact (smul_right_injective _ h comm).symm

theorem centralUnit_id_ne_zero (s : TensorIdentityAut C) : 𝟙 s.centralUnit ≠ 0 := by
  intro h
  apply one_ne_zero (α := k)
  apply (IsTensorCategory.unit_scalars (k := k) (C := C)).injective
  rw [map_one, map_zero]
  exact congrArg CategoryTheory.End.of (congrArg Center.Hom.f h)

end Tensor

section
variable {k : Type} [Field k] {C : Type 1} [Category.{0} C] [TensorCategory k C]
  {P : Type 1} [Category.{0} P] [Abelian P] [Linear k P]

attribute [local instance] TensorCategory.center

/-- A nontrivial tensor automorphism of the identity fixing all underlying
central objects obstructs factorizability for every Deligne product model. -/
theorem not_factorizable_center (s : TensorIdentityAut C)
    (X : C) (hx : s.app X ≠ 𝟙 X)
    (fixes : ∀ Y : Center C, s.app Y.1 = 𝟙 _)
    (T : DeligneTensorProduct.{0,1} k (Center C) (Center C) P) :
    ¬ IsFactorizable k (Center C) T := by
  intro h
  let : (centerLift k (Center C) T).IsEquivalence := h
  exact centerLift_not_full T s.centralUnit (fun Y => s.centralUnit_transparent Y (fixes Y))
    (s.centralUnit_id_ne_zero k) (s.centralUnit_hom_zero k X hx) inferInstance

end

end CatLib.TensorIdentityAut
