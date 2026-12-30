/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:28:24 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTwist

/-!
# Exchanges with ambient homogeneous objects

The enhanced exchange moves a relative central object past a homogeneous
object in the ambient category. Its target uses the inverse degree. We
relate the two orientations of this exchange by factoring the original
half-braiding on a neutral product.

The result addresses quantum-topology 4934c65, R1449,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
attribute [local instance] relativeFusion relativeFintype
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))
local notation "T" g:max => act R g

namespace RelativeTranslation
variable (s : RelativeTranslation γ hf) {g : G} {X Y : C} {A B : RelativeCenter (γ.component k C 1).ι}

local notation "canc" g:max => cancelIsoOfMul R (mul_inv_cancel g)

/-- Move `A` from the left across a homogeneous ambient object. -/
def enhanced (hx : γ.component k C g X) (A : R) :
    A.1 ⊗ X ≅ X ⊗ ((T g⁻¹).obj A).1 :=
  whiskerRightIso ((U).mapIso ((canc g).symm.app A)) X ≪≫
    s.test hx ((T g⁻¹).obj A)

@[reassoc] theorem enhanced_natural (hx : γ.component k C g X) (f : A ⟶ B) :
    f.f ▷ X ≫ (s.enhanced hx B).hom =
      (s.enhanced hx A).hom ≫ X ◁ ((T g⁻¹).map f).f := by
  have h := congrArg RelativeCenter.Hom.f ((canc g).inv.naturality f)
  change f.f ≫ _ = _ at h
  simp only [enhanced, Iso.trans_hom, whiskerRightIso_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, Category.assoc]
  rw [← s.test_natural, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  exact congrArg (fun a => a ▷ X ≫ _) h

@[reassoc] theorem enhanced_map (hx : γ.component k C g X) {Z : Center C}
    (i : A ⟶ (J).obj Z) :
    (s.enhanced hx A).hom ≫ X ◁ ((T g⁻¹).map i ≫ (s.u g⁻¹ Z).hom).f =
      i.f ▷ X ≫ (Z.2.β X).hom := by
  have h : (canc g).inv.app ((J).obj Z) ≫
      (T g).map (s.u g⁻¹ Z).hom ≫ (s.u g Z).hom = 𝟙 _ := by
    erw [← (s.comparison.obj Z).cancelIsoOfMul_app (mul_inv_cancel g), Iso.inv_hom_id_app]
  change _ ≫ X ◁ (((T g⁻¹).map i).f ≫ (s.u g⁻¹ Z).hom.f) = _
  rw [whiskerLeft_comp, ← s.enhanced_natural_assoc]
  simp only [enhanced, Iso.trans_hom, whiskerRightIso_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, Category.assoc]
  rw [s.test_inclusion, ← comp_whiskerRight_assoc _ ((T g).map (s.u g⁻¹ Z).hom ≫ (s.u g Z).hom).f]
  have e := congrArg RelativeCenter.Hom.f h
  change ((canc g).inv.app ((J).obj Z)).f ≫ ((T g).map (s.u g⁻¹ Z).hom ≫ (s.u g Z).hom).f = 𝟙 _ at e
  erw [e, id_whiskerRight, Category.id_comp]

omit [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
theorem pair_map {D : R} {Z : Center C} (i : A ⟶ (J).obj Z) (j : B ⟶ (J).obj Z)
    (k' : D ⟶ (J).obj Z) (x : A.1 ⊗ X ≅ X ⊗ B.1) (y : B.1 ⊗ Y ≅ Y ⊗ D.1)
    (u : x.hom ≫ X ◁ j.f = i.f ▷ X ≫ (Z.2.β X).hom)
    (v : y.hom ≫ Y ◁ k'.f = j.f ▷ Y ≫ (Z.2.β Y).hom) :
    i.f ▷ (X ⊗ Y) ≫ (Z.2.β (X ⊗ Y)).hom =
      ((α_ A.1 X Y).inv ≫ x.hom ▷ Y ≫ (α_ _ _ _).hom ≫
        X ◁ y.hom ≫ (α_ _ _ _).inv) ≫ (X ⊗ Y) ◁ k'.f := by
  rw [Z.2.monoidal]
  simp only [Category.assoc]
  erw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc, v,
    whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, u, comp_whiskerRight (i.f ▷ X),
    Category.assoc, ← associator_inv_naturality_left_assoc]
  rfl

omit [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
private theorem factor_pair (h : γ.component k C 1 (X ⊗ Y)) {Z : Center C}
    (r : Retract A ((J).obj Z)) (i : B ⟶ (J).obj Z)
    (x : A.1 ⊗ X ≅ X ⊗ B.1) (y : B.1 ⊗ Y ≅ Y ⊗ A.1)
    (u : x.hom ≫ X ◁ i.f = r.i.f ▷ X ≫ (Z.2.β X).hom)
    (v : y.hom ≫ Y ◁ r.i.f = i.f ▷ Y ≫ (Z.2.β Y).hom) :
    (A.2.β ⟨X ⊗ Y,h⟩).hom =
      (α_ A.1 X Y).inv ≫ x.hom ▷ Y ≫ (α_ _ _ _).hom ≫
        X ◁ y.hom ≫ (α_ _ _ _).inv := by
  apply (cancel_mono ((r.map ((U) ⋙ tensorLeft (X ⊗ Y))).i)).mp
  change _ ≫ (X ⊗ Y) ◁ r.i.f = _ ≫ (X ⊗ Y) ◁ r.i.f
  erw [← r.i.comm ⟨X ⊗ Y,h⟩]
  change r.i.f ▷ (X ⊗ Y) ≫ (Z.2.β (X ⊗ Y)).hom = _
  exact pair_map r.i i r.i _ _ u v

/-- Factor the relative crossing of a neutral test object `X ⊗ Y`. -/
theorem enhanced_test (hx : γ.component k C g X) (hy : γ.component k C g⁻¹ Y) (A : R) :
    (A.2.β ⟨X ⊗ Y, by simpa using γ.tensor_support hx hy⟩).hom =
      (α_ A.1 X Y).inv ≫ (s.enhanced hx A).hom ▷ Y ≫ (α_ _ _ _).hom ≫
        X ◁ (s.test hy A).hom ≫ (α_ _ _ _).inv := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts A
  exact factor_pair _ r _ _ _ (s.enhanced_map hx r.i) (s.test_inclusion hy r.i)

/-- The other order recovers the relative crossing on the translated object. -/
theorem test_enhanced (hx : γ.component k C g X) (hy : γ.component k C g⁻¹ Y) (A : R) :
    (((T g⁻¹).obj A).2.β ⟨Y ⊗ X, by simpa using γ.tensor_support hy hx⟩).hom =
      (α_ _ Y X).inv ≫ (s.test hy A).hom ▷ X ≫ (α_ _ _ _).hom ≫
        Y ◁ (s.enhanced hx A).hom ≫ (α_ _ _ _).inv := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts A
  exact factor_pair _ (s.probeRetract g⁻¹ r) _ _ _
    (s.test_inclusion hy r.i) (s.enhanced_map hx r.i)

omit [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)] in
/-- A cup supported on the neutral part slides through the relative half-braiding. -/
theorem neutral_cup (hx : γ.component k C 1 X) (A : R) (u : 𝟙_ C ⟶ X) :
    (ρ_ A.1).inv ≫ A.1 ◁ u ≫ (A.2.β ⟨X, hx⟩).hom =
      (λ_ A.1).inv ≫ u ▷ A.1 := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts A
  apply (cancel_mono ((r.map ((U) ⋙ tensorLeft X)).i)).mp
  change _ ≫ X ◁ r.i.f = _ ≫ X ◁ r.i.f
  erw [Category.assoc, Category.assoc, ← r.i.comm ⟨X,hx⟩]
  change (ρ_ A.1).inv ≫ A.1 ◁ u ≫ r.i.f ▷ X ≫ (Z.2.β X).hom = _
  erw [whisker_exchange_assoc, Z.2.naturality, HalfBraiding.β_unit_hom]
  rw [Category.assoc (λ_ _).inv, ← whisker_exchange]
  let f : A.1 ⟶ Z.1 := r.i.f
  change (ρ_ _).inv ≫ f ▷ _ ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ u ▷ _ = (λ_ _).inv ≫ _ ◁ f ≫ u ▷ Z.1
  simp

/-- Enhanced exchange on a homogeneous object followed by a neutral one. -/
theorem enhanced_neutral (hx : γ.component k C g X) (hy : γ.component k C 1 Y) (A : R) :
    (s.enhanced (show γ.component k C g (X ⊗ Y) by simpa using γ.tensor_support hx hy) A).hom =
      (α_ A.1 X Y).inv ≫ (s.enhanced hx A).hom ▷ Y ≫ (α_ _ _ _).hom ≫
        X ◁ (((T g⁻¹).obj A).2.β ⟨Y,hy⟩).hom ≫ (α_ _ _ _).inv := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts A
  let z := s.probeRetract g⁻¹ r
  apply (cancel_mono ((z.map ((U) ⋙ tensorLeft (X ⊗ Y))).i)).mp
  change _ ≫ (X ⊗ Y) ◁ ((T g⁻¹).map r.i ≫ (s.u g⁻¹ Z).hom).f = _ ≫ (X ⊗ Y) ◁ z.i.f
  rw [s.enhanced_map]
  exact pair_map r.i z.i z.i (s.enhanced hx A) (((T g⁻¹).obj A).2.β ⟨Y,hy⟩)
    (s.enhanced_map hx r.i) (z.i.comm ⟨Y,hy⟩).symm

/-- Multiplication of inverse translates. -/
def inverseMul {g h : G} (C : Type*) [Category* C] [CategoricalGroupAction G C] :
    act C g⁻¹ ⋙ act C h⁻¹ ≅ act C (g*h)⁻¹ :=
  mulIso C h⁻¹ g⁻¹ ≪≫ eqToIso (congrArg (act C) (mul_inv_rev g h).symm)

omit [Fact γ.NeutralNonzero] in
theorem probe_inverseMul {h : G} {Z : Center C} (i : A ⟶ (J).obj Z) :
    (inverseMul (g := g) (h := h) R).hom.app A ≫ s.probe (g*h)⁻¹ i =
      s.probe h⁻¹ (s.probe g⁻¹ i) := by
  have e (t : G) (ht : h⁻¹ * g⁻¹ = t) :
      (eqToIso (congrArg (act R) ht)).hom.app A ≫ s.probe t i = s.probe (h⁻¹ * g⁻¹) i := by
    subst t
    simp
  rw [inverseMul, Iso.trans_hom, NatTrans.comp_app, Category.assoc, e _ (mul_inv_rev g h).symm, s.probe_product,
    Iso.hom_inv_id_app_assoc]

/-- Enhanced exchange on an arbitrary product. -/
theorem enhanced_product {h : G} (hx : γ.component k C g X) (hy : γ.component k C h Y) (A : R) :
    (s.enhanced (γ.tensor_support hx hy) A).hom =
      (α_ A.1 X Y).inv ≫ (s.enhanced hx A).hom ▷ Y ≫ (α_ _ _ _).hom ≫
        X ◁ (s.enhanced hy ((T g⁻¹).obj A)).hom ≫ (α_ _ _ _).inv ≫
          (X ⊗ Y) ◁ ((inverseMul (g := g) (h := h) R).hom.app A).f := by
  obtain ⟨Z,⟨r⟩⟩ := γ.relativeRetracts A
  let z := s.probeRetract (g*h)⁻¹ r
  apply (cancel_mono ((z.map ((U) ⋙ tensorLeft (X ⊗ Y))).i)).mp
  change _ ≫ (X ⊗ Y) ◁ ((T (g*h)⁻¹).map r.i ≫ (s.u (g*h)⁻¹ Z).hom).f =
    _ ≫ (X ⊗ Y) ◁ (s.probe (g*h)⁻¹ r.i).f
  rw [s.enhanced_map]
  have e := congrArg RelativeCenter.Hom.f (s.probe_inverseMul (g := g) (h := h) r.i)
  change ((inverseMul (g := g) (h := h) R).hom.app A).f ≫ (s.probe (g*h)⁻¹ r.i).f = _ at e
  simp only [Category.assoc, ← whiskerLeft_comp, e]
  simpa only [Category.assoc] using pair_map r.i (s.probe g⁻¹ r.i)
    (s.probe h⁻¹ (s.probe g⁻¹ r.i)) (s.enhanced hx A) (s.enhanced hy ((T g⁻¹).obj A))
    (s.enhanced_map hx r.i) (s.enhanced_map hy (s.probe g⁻¹ r.i))

end RelativeTranslation
end CatLib.FusionGrading
