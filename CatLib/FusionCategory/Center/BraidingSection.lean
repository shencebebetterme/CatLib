/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:45:25 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # Braidings from full tensor sections of the Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Membership of a central object in the image of the braiding section. -/
def braidingImage (b : BraidedCategory C) : ObjectProperty (Center C) :=
  letI := b
  (Center.ofBraided C).essImage

theorem braidingImage_iff (b : BraidedCategory C) (Z : Center C) :
    braidingImage b Z ↔ ∀ V : C, Z.2.β V = b.braiding Z.1 V := by
  let := b
  constructor
  · rintro ⟨X,⟨e⟩⟩ V
    have iso : IsIso e.hom.f := (Center.forget C).map_isIso e.hom
    apply Iso.ext
    apply (cancel_epi (e.hom.f ▷ V)).mp
    exact (e.hom.comm V).trans (b.braiding_naturality_left e.hom.f V).symm
  intro h
  let f : (Center.ofBraided C).obj Z.1 ⟶ Z := ⟨𝟙 Z.1,fun V => by
    erw [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id,h]
    rfl⟩
  let : IsIso f.f := inferInstanceAs (IsIso (𝟙 Z.1))
  exact ⟨Z.1,⟨Center.isoMk f⟩⟩

theorem braidingImage_injective : Function.Injective (braidingImage (C := C)) := by
  intro b c e
  have eq (X Y : C) : b.braiding X Y = c.braiding X Y := by
    let := b
    have mem : braidingImage c ((Center.ofBraided C).obj X) := by
      rw [← e]
      exact (Center.ofBraided C).obj_mem_essImage X
    exact (braidingImage_iff c _).mp mem Y
  cases b
  cases c
  congr
  exact funext fun X => funext (eq X)

/-- Half-braidings over every object, compatible with every arrow
between the underlying objects and closed under tensor products. -/
structure IsBraidingSection (P : ObjectProperty (Center C)) : Prop where
  lift : ∀ X : C, ∃ b : HalfBraiding X, P ⟨X,b⟩
  full : ∀ {X Y : Center C}, P X → P Y → ∀ f : X.1 ⟶ Y.1, ∀ V : C,
    f ▷ V ≫ (Y.2.β V).hom = (X.2.β V).hom ≫ V ◁ f
  tensor : ∀ {X Y : Center C}, P X → P Y → P (X ⊗ Y)

namespace IsBraidingSection
variable {P : ObjectProperty (Center C)} (s : IsBraidingSection P)

include s in
/-- Fullness detects equality of central structures on a fixed carrier. -/
theorem unique {X : C} {b c : HalfBraiding X} (x : P ⟨X,b⟩) (y : P ⟨X,c⟩) (V : C) :
    b.β V = c.β V := by
  have e := s.full y x (𝟙 X) V
  rw [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id] at e
  exact Iso.ext e

/-- The two hexagons come from the individual half-braidings and from
tensor closure, respectively. -/
@[instance_reducible] def braiding : BraidedCategory C where
  braiding X Y := (s.lift X).choose.β Y
  braiding_naturality_right X _ _ f := (s.lift X).choose.naturality f
  braiding_naturality_left {X Y} f V := s.full (s.lift X).choose_spec (s.lift Y).choose_spec f V
  hexagon_forward X Y Z := by
    rw [HalfBraiding.monoidal]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc]
  hexagon_reverse X Y Z := by
    let A : Center C := ⟨X,(s.lift X).choose⟩
    let B : Center C := ⟨Y,(s.lift Y).choose⟩
    have eq : (s.lift (X ⊗ Y)).choose.β Z = (A ⊗ B).2.β Z :=
      s.unique (s.lift _).choose_spec (s.tensor (s.lift X).choose_spec (s.lift Y).choose_spec) Z
    rw [eq,Center.tensor_β]
    simp only [A,B,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
      Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.inv_hom_id_assoc]

theorem image_eq (closed : ∀ {X Y : Center C}, (X ≅ Y) → P X → P Y) :
    braidingImage s.braiding = P := by
  ext Z
  constructor
  · rintro ⟨X,⟨e⟩⟩
    exact closed e (s.lift X).choose_spec
  intro z
  exact (braidingImage_iff _ Z).mpr fun V => s.unique z (s.lift _).choose_spec V

end IsBraidingSection
end CatLib.FusionCenter
