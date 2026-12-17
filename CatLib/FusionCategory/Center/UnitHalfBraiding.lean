/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:17:28 +08:00
-/
module

public import CatLib.FusionCategory.Center.IdentityAutBasic
public import CatLib.TensorCategory.Center.EndHalfBraiding

/-! # Central structures on the tensor unit (EGNO 9.2.5)

A crossing of the unit with Y becomes an automorphism of Y after removing
the two unit constraints. Its hexagon is the tensor axiom for this
automorphism. The construction only uses the monoidal category structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Transport a half-braiding along an isomorphism of its underlying object. -/
def transportHalfBraiding {X Y : C} (b : HalfBraiding X) (e : X ≅ Y) : HalfBraiding Y where
  β Z := whiskerRightIso e.symm Z ≪≫ b.β Z ≪≫ whiskerLeftIso Z e
  naturality {U V} f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
    rw [whisker_exchange_assoc, b.naturality_assoc, whisker_exchange f e.hom]
  monoidal U V := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
    rw [b.monoidal]
    simp only [comp_whiskerRight,whiskerLeft_comp,Category.assoc]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
      e.hom_inv_id, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    monoidal

/-- Transport preserves the central isomorphism class. -/
def transportCenterIso (Z : Center C) {Y : C} (e : Z.1 ≅ Y) :
    Z ≅ (⟨Y, transportHalfBraiding Z.2 e⟩ : Center C) := by
  refine Center.isoMk ⟨e.hom, fun U => ?_⟩
  change _ ≫ e.inv ▷ U ≫ _ = _
  rw [← comp_whiskerRight_assoc,e.hom_inv_id,id_whiskerRight,Category.id_comp]
  rfl

/-- Remove the two unitors from a half-braiding on the unit. -/
def ofUnitHalfBraiding (b : HalfBraiding (𝟙_ C)) : TensorIdentityAut C := by
  let e : 𝟭 C ≅ 𝟭 C := NatIso.ofComponents (fun X => (λ_ X).symm ≪≫ b.β X ≪≫ ρ_ X) (by
    intro X Y f
    change f ≫ (λ_ Y).inv ≫ (b.β Y).hom ≫ (ρ_ Y).hom = _ ≫ f
    simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, b.naturality_assoc, rightUnitor_naturality])
  refine ⟨Aut.of e, show e.hom.IsMonoidal from ?_⟩
  constructor
  · change 𝟙 _ ≫ (λ_ _).inv ≫ (b.β _).hom ≫ (ρ_ _).hom = 𝟙 _
    rw [show (b.β _).hom = _ from FusionCenter.halfBraiding_unit (⟨_,b⟩ : Center C)]
    monoidal
  · intro X Y
    change 𝟙 _ ≫ (λ_ _).inv ≫ (b.β (X ⊗ Y)).hom ≫ (ρ_ _).hom = (e.hom.app X ⊗ₘ e.hom.app Y) ≫ 𝟙 (X ⊗ Y)
    rw [b.monoidal]
    dsimp only [e,NatIso.ofComponents_hom_app,Iso.trans_hom,Iso.symm_hom]
    rw [tensorHom_def]
    monoidal

theorem centralUnit_ofUnitHalfBraiding (b : HalfBraiding (𝟙_ C)) :
    (ofUnitHalfBraiding b).centralUnit.2 = b := by
  have h (X : C) : (((ofUnitHalfBraiding b).centralUnit.2).β X).hom = (b.β X).hom := by
    change (𝟙_ C) ◁ ((λ_ X).inv ≫ (b.β X).hom ≫ (ρ_ X).hom) ≫ (λ_ X).hom ≫ (ρ_ X).inv = _
    rw [leftUnitor_naturality_assoc]
    simp
  have eq := funext fun X => Iso.ext (h X)
  have ext {a c : HalfBraiding (𝟙_ C)} (e : a.β = c.β) : a = c := by
    cases a
    cases c
    cases e
    rfl
  exact ext eq

/-- Central objects whose underlying object is isomorphic to the unit
arise from monoidal natural automorphisms of the identity. -/
theorem exists_centralUnit (Z : Center C) (e : Z.1 ≅ 𝟙_ C) :
    ∃ s : TensorIdentityAut C, Nonempty (Z ≅ s.centralUnit) := by
  let b := transportHalfBraiding Z.2 e
  refine ⟨ofUnitHalfBraiding b, ?_⟩
  have h : (ofUnitHalfBraiding b).centralUnit = ⟨𝟙_ C,b⟩ :=
    Sigma.ext rfl (heq_of_eq (centralUnit_ofUnitHalfBraiding b))
  rw [h]
  exact ⟨transportCenterIso Z e⟩

/-- The trivial automorphism supplies the usual central tensor unit. -/
def centralUnitOneIso : (1 : TensorIdentityAut C).centralUnit ≅ 𝟙_ (Center C) := by
  refine Center.isoMk ⟨𝟙 _, fun U => ?_⟩
  change (𝟙 (𝟙_ C)) ▷ U ≫ _ =
    ((𝟙_ C) ◁ (1 : TensorIdentityAut C).app U ≫ ((𝟙_ (Center C)).2.β U).hom) ≫ U ◁ 𝟙 (𝟙_ C)
  simp [one_app]
  monoidal

end CatLib.TensorIdentityAut

