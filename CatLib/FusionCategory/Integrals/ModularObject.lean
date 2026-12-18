/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:05:23 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Cointegral
public import CatLib.TensorCategory.Distinguished.Invertible

/-! # The modular object and categorical cointegrals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {I : C ⥤ Center C}
  (a : Center.forget C ⊣ I) {Z W : Center C}

/-- A central morphism is exactly a map intertwining the two coactions. -/
theorem central_iff (f : Z.1 ⟶ W.1) :
    (∀ X, f ▷ X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f) ↔
      (a.unit.app Z).f ≫ (I.map f).f = f ≫ (a.unit.app W).f := by
  constructor
  · intro h
    exact congrArg Center.Hom.f (a.unit.naturality (show Z ⟶ W from ⟨f,h⟩)).symm
  · intro h X
    let g := a.unit.app Z ≫ I.map f
    have hg : g.f ≫ a.counit.app W.1 = f :=
      (a.homEquiv Z W.1).symm_apply_apply f
    have hw : (a.unit.app W).f ≫ a.counit.app W.1 = 𝟙 W.1 := a.left_triangle_components W
    have hx := g.comm X
    erw [show g.f = f ≫ (a.unit.app W).f from h, comp_whiskerRight, assoc,
      (a.unit.app W).comm, ← assoc] at hx
    calc
      _ = (f ▷ X ≫ (W.2.β X).hom) ≫ X ◁ (a.unit.app W).f ≫ X ◁ a.counit.app W.1 := by
        rw [← whiskerLeft_comp, hw, whiskerLeft_id, comp_id]
      _ = _ := by
        erw [← assoc, hx, assoc, ← whiskerLeft_comp, ← show g.f = _ from h, hg]
        rfl

/-- Equation (4.3). The comonad is the one induced by the forgetful adjunction. -/
def IsCointegral {D : C} (l : (I.obj D).1 ⟶ 𝟙_ C) : Prop :=
  (a.unit.app (I.obj D)).f ≫ (I.map l).f =
    l ≫ (MonObj.one (X := (TensorFunctor.inducedUnitAlgebra a).X)).f

theorem cointegral_iff {D : C} (l : (I.obj D).1 ⟶ 𝟙_ C) :
    IsCointegral a l ↔ ∃ t : I.obj D ⟶ 𝟙_ (Center C), t.f = l := by
  have h : MonObj.one (X := (TensorFunctor.inducedUnitAlgebra a).X) =
      a.unit.app (𝟙_ (Center C)) := by
    apply (a.homEquiv _ _).symm.injective
    exact (inducedUnit_one_counit a).trans (a.left_triangle_components (𝟙_ (Center C))).symm
  unfold IsCointegral
  rw [h, ← central_iff a (W := 𝟙_ (Center C)) l]
  exact ⟨fun e => ⟨⟨l,e⟩,rfl⟩, by rintro ⟨t,rfl⟩; exact t.comm⟩

end

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
  {D : C} (hD : IsDistinguishedObject D)

include k a hD in
/-- Lemma 4.1. The modular object is characterized among simples by a
nonzero map from its induction to the unit of the center. -/
theorem modular_object (X : C) [Simple X] :
    (∃ l : I.obj X ⟶ 𝟙_ (Center C), l ≠ 0) ↔ Nonempty (X ≅ D) := by
  let := hD.1
  let := a.isRightAdjoint
  let : I.Additive := Functor.additive_of_preserves_binary_products I
  obtain ⟨l,hl⟩ := exists_cointegral k a hD
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨f,rfl⟩ := (hl X).surjective t
    have hf : f ≠ 0 := by rintro rfl; simp at ht
    let := (isIso_iff_nonzero f).mpr hf
    exact ⟨asIso f⟩
  · rintro ⟨i⟩
    refine ⟨_,show I.map i.hom ≫ l ≠ 0 from ?_⟩
    intro z
    exact (isIso_iff_nonzero i.hom).mp inferInstance ((hl X).injective (by simpa using z))

include hD a in
/-- Lemma 4.6. The cointegrals form a line over k. -/
theorem cointegral_dimension : Module.finrank k (I.obj D ⟶ 𝟙_ (Center C)) = 1 := by
  let := hD.1
  let := a.isRightAdjoint
  let : I.Additive := Functor.additive_of_preserves_binary_products I
  let := ModuleAdjunction.rightAdjoint_kLinear k a
  obtain ⟨l,hl⟩ := exists_cointegral k a hD
  let t := (Linear.rightComp k (I.obj D) l).comp (I.mapLinearMap k (X := D) (Y := D))
  rw [← (LinearEquiv.ofBijective t (hl D)).finrank_eq]
  exact finrank_endomorphism_simple_eq_one k D

include k hD a in
/-- Any nonzero cointegral represents the same functor. -/
theorem representable (l : I.obj D ⟶ 𝟙_ (Center C)) (nz : l ≠ 0) (X : C) :
    Function.Bijective (fun f : X ⟶ D => I.map f ≫ l) := by
  let := hD.1
  let := a.isRightAdjoint
  let : I.Additive := Functor.additive_of_preserves_binary_products I
  obtain ⟨t,ht⟩ := exists_cointegral k a hD
  obtain ⟨f,rfl⟩ := (ht D).surjective l
  have hf : f ≠ 0 := by rintro rfl; simp at nz
  let := (isIso_iff_nonzero f).mpr hf
  convert (ht X).comp (asIso f).homToEquiv.bijective using 1
  funext g
  change _ = I.map (g ≫ f) ≫ t
  rw [I.map_comp, assoc]

end CatLib.FusionCenter.Integrals
