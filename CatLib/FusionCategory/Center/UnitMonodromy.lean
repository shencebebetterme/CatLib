/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:07:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import CatLib.FusionCategory.Center.Abelian

/-! # Monodromy with a central lift of the unit

Moving such a lift twice around a central object evaluates the corresponding
tensor automorphism on its underlying object. The formulas hold without
rigidity, including the criterion for transparency.
-/

@[expose] public section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem app_unit (s : TensorIdentityAut C) : s.app (𝟙_ C) = 𝟙 _ := by
  have e := (show s.val.asIso.hom.IsMonoidal from s.property).unit
  change 𝟙 _ ≫ s.app (𝟙_ C) = 𝟙 _ at e
  simpa only [Category.id_comp] using e

theorem centralUnit_self (s : TensorIdentityAut C) :
    (β_ s.centralUnit s.centralUnit).hom = 𝟙 _ := by
  apply Center.ext
  change (𝟙_ C) ◁ s.app (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv = 𝟙 _
  rw [app_unit,whiskerLeft_id,Category.id_comp,unitors_equal,Iso.hom_inv_id]

theorem centralUnit_monodromy_f (s : TensorIdentityAut C) (Z : Center C) :
    (doubleBraiding s.centralUnit Z).hom.f = (𝟙_ C) ◁ s.app Z.1 := by
  change ((𝟙_ C) ◁ s.app Z.1 ≫ (λ_ Z.1).hom ≫ (ρ_ Z.1).inv) ≫ (Z.2.β (𝟙_ C)).hom = _
  rw [HalfBraiding.β_unit_hom]
  simp

theorem centralizes_centralUnit_iff (s : TensorIdentityAut C) (Z : Center C) :
    Centralizes s.centralUnit Z ↔ s.app Z.1 = 𝟙 _ := by
  constructor
  · intro h
    have e := congrArg Center.Hom.f h
    rw [s.centralUnit_monodromy_f] at e
    let := (isTensorInvertible_unit (C := C)).isEquivalence_tensorLeft
    apply (tensorLeft (𝟙_ C)).map_injective
    change (𝟙_ C) ◁ s.app Z.1 = (𝟙_ C) ◁ 𝟙 _
    rw [e,whiskerLeft_id]
    rfl
  · intro h
    apply Center.ext
    rw [centralUnit_monodromy_f,h,whiskerLeft_id]
    rfl

theorem centralUnit_monodromy_iff {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (s : TensorIdentityAut C) (Z : Center C) (a : k) :
    (doubleBraiding s.centralUnit Z).hom = a • 𝟙 _ ↔ s.app Z.1 = a • 𝟙 _ := by
  constructor
  · intro h
    have e := congrArg Center.Hom.f h
    rw [s.centralUnit_monodromy_f] at e
    let := (isTensorInvertible_unit (C := C)).isEquivalence_tensorLeft
    apply (tensorLeft (𝟙_ C)).map_injective
    change (𝟙_ C) ◁ s.app Z.1 = (𝟙_ C) ◁ (a • 𝟙 _)
    rw [e,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id]
    rfl
  · intro h
    apply Center.ext
    rw [centralUnit_monodromy_f,h,MonoidalLinear.whiskerLeft_smul,whiskerLeft_id]
    rfl

end CatLib.TensorIdentityAut
