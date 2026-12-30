/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:40:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeContraction

/-!
# Recovering the graded center action from its splittings

The crossing with the neutral component, multiplication of inverse
translates and the unit maps are the maps induced on the images of
the projectors by the original relative half-braiding.

Adapted from quantum-topology 4934c65, R1449, GCentre/Construction,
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
local notation "T" g:max => act R g

namespace RelativeTranslation
variable (s : RelativeTranslation γ hf) (p : PivotalStructure C) {g h : G} {V W X Y : C}

/-- Exchange with a product and close its first factor. -/
private theorem close_product (hv : γ.component k C g V)
    {t : G} (hw : γ.component k C t W) (hx : γ.component k C t (V ⊗ X))
    (A : R) (f : ((T g⁻¹).obj A).1 ⊗ X ⟶ X ⊗ ((T t⁻¹).obj A).1)
    (e : (s.enhanced hx A).hom =
      (α_ _ _ _).inv ≫ (s.enhanced hv A).hom ▷ X ≫ (α_ _ _ _).hom ≫
        V ◁ f ≫ (α_ _ _ _).inv) :
    ((α_ (Vᘁ : C) (A.1 ⊗ V) X).hom ≫ (Vᘁ : C) ◁ (α_ A.1 V X).hom) ≫
      project k p V (openExchange p hw hx A ≫ (α_ V X _).hom) =
        s.projection p hv A ▷ X ≫ f ≫ X ◁ s.inclusion p hw A := by
  rw [s.openExchange_eq, e]
  have m := project_right k p (W := X) (s.enhanced hv A).hom
  rw [Category.assoc _ ((V ⊗ X) ◁ _), associator_naturality_right]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, ← Category.assoc _ _ (V ◁ _), ← Category.assoc _ _ (V ◁ _),
    project_post, ← Category.assoc, ← Category.assoc]
  exact m =≫ _

/-- The neutral crossing on a translate is induced by the neutral
crossing of the original object on `V ⊗ X ⊗ V*`. -/
theorem halfBraiding_eq (hp : p.IsSpherical) (hv : γ.component k C g V)
    (dv : p.scalarDim k V ≠ 0) (hx : γ.component k C 1 X) (A : R) :
    (((T g⁻¹).obj A).2.β ⟨X,hx⟩).hom =
      s.inclusion p hv A ▷ X ≫
        ((α_ _ _ _).hom ≫ (Vᘁ : C) ◁ (α_ A.1 V X).hom) ≫
          project k p V (openExchange p hv (show γ.component k C g (V ⊗ X) by
            simpa using γ.tensor_support hv hx) A ≫ (α_ V X _).hom) ≫
              X ◁ s.projection p hv A := by
  rw [← Category.assoc _ (project _ _ _ _) _, s.close_product p hv hv _ A _
    (s.enhanced_neutral hv hx A)]
  simp only [Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight_assoc,
    s.inclusion_projection p hp hv dv, whiskerLeft_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]

/-- Composition of two presentations using only the original relative
half-braiding and the two normalized closures. -/
def compose (hv : γ.component k C g V) (hx : γ.component k C h X)
    (hw : γ.component k C (g*h) W) (A : R) :
    (Xᘁ : C) ⊗ (((Vᘁ : C) ⊗ (A.1 ⊗ V)) ⊗ X) ⟶ (Wᘁ : C) ⊗ (A.1 ⊗ W) :=
  (Xᘁ : C) ◁ ((α_ _ _ _).hom ≫ (Vᘁ : C) ◁ (α_ A.1 V X).hom) ≫
    project k p X (project k p V (openExchange p hw (γ.tensor_support hv hx) A ≫ (α_ V X _).hom))

theorem compose_eq (hv : γ.component k C g V) (hx : γ.component k C h X)
    (hw : γ.component k C (g*h) W) (A : R) :
    compose p hv hx hw A =
      (Xᘁ : C) ◁ (s.projection p hv A ▷ X) ≫
        s.projection p hx ((T g⁻¹).obj A) ≫
          ((inverseMul (g := g) (h := h) R).hom.app A).f ≫ s.inclusion p hw A := by
  let m := ((inverseMul (g := g) (h := h) R).hom.app A).f
  have e : (s.enhanced (γ.tensor_support hv hx) A).hom =
      (α_ _ _ _).inv ≫ (s.enhanced hv A).hom ▷ X ≫ (α_ _ _ _).hom ≫
        V ◁ ((s.enhanced hx ((T g⁻¹).obj A)).hom ≫ X ◁ m) ≫ (α_ _ _ _).inv := by
    rw [s.enhanced_product, whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]
  rw [compose, ← project_pre, s.close_product p hv hw _ A _ e, project_pre,
    Category.assoc, ← whiskerLeft_comp, project_post]
  rfl

/-- The induced map is the canonical composition comparison of the action. -/
theorem inverseMul_eq (hp : p.IsSpherical) (hv : γ.component k C g V) (dv : p.scalarDim k V ≠ 0)
    (hx : γ.component k C h X) (dx : p.scalarDim k X ≠ 0)
    (hw : γ.component k C (g*h) W) (dw : p.scalarDim k W ≠ 0) (A : R) :
    ((inverseMul (g := g) (h := h) R).hom.app A).f =
      s.inclusion p hx ((T g⁻¹).obj A) ≫ (Xᘁ : C) ◁ (s.inclusion p hv A ▷ X) ≫
        compose p hv hx hw A ≫ s.projection p hw A := by
  rw [s.compose_eq]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
    s.inclusion_projection p hp hv dv, s.inclusion_projection p hp hx dx,
    s.inclusion_projection p hp hw dw, id_whiskerRight, whiskerLeft_id,
    Category.id_comp, Category.comp_id, ← Category.assoc (s.inclusion p hx _)]

/-- Identify the test in a degree equal to the unit, including transport. -/
private theorem test_one {t : G} (e : t = 1) (hx : γ.component k C t X) (A : R) :
    ((oneIso G R).inv.app A ≫ eqToHom (congrArg (fun g => (T g).obj A) e.symm)).f ▷ X ≫
      (s.test hx A).hom = (A.2.β ⟨X, e ▸ hx⟩).hom := by
  subst t
  rw [eqToHom_refl, Category.comp_id, s.test_neutral, ← comp_whiskerRight_assoc]
  have h := congrArg RelativeCenter.Hom.f ((oneIso G R).inv_hom_id_app A)
  change ((oneIso G R).inv.app A).f ≫ ((oneIso G R).hom.app A).f = 𝟙 A.1 at h
  erw [h, id_whiskerRight, Category.id_comp]

/-- The comparison from the identity functor is induced by the pivotal
cup and the original crossing with the dual of a neutral object. -/
theorem actionUnit_eq (hp : p.IsSpherical) (hv : γ.component k C 1 V)
    (dv : p.scalarDim k V ≠ 0) (A : R) :
    ((oneIso G R).inv.app A ≫
      eqToHom (congrArg (fun g => (T g).obj A) (inv_one (G := G)).symm)).f =
      ((ρ_ A.1).inv ≫ A.1 ◁ rotationCup p V ≫ (α_ _ _ _).inv ≫
        (A.2.β ⟨(Vᘁ : C),γ.neutral_rightDual hv⟩).hom ▷ V ≫ (α_ _ _ _).hom) ≫
          s.projection p hv A := by
  have h := s.test_one (inv_one (G := G)) (γ.rightDual_support hv) A
  let a := ((oneIso G R).inv.app A ≫
    eqToHom (congrArg (fun g => (T g).obj A) (inv_one (G := G)).symm)).f
  have m : a ≫ s.inclusion p hv A =
      (ρ_ A.1).inv ≫ A.1 ◁ rotationCup p V ≫ (α_ _ _ _).inv ≫
        (A.2.β ⟨(Vᘁ : C),γ.neutral_rightDual hv⟩).hom ▷ V ≫ (α_ _ _ _).hom := by
    unfold inclusion
    rw [← h, comp_whiskerRight]
    erw [Category.assoc (a ▷ _ ▷ _), ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      rightUnitor_inv_naturality_assoc]
    rfl
  rw [← m, Category.assoc, s.inclusion_projection p hp hv dv, Category.comp_id]

/-- On the canonical images the comparison between any two presentations
is the identity. Consequently this constant cone is also universal among
monoidal endofunctors with monoidal natural transformations. -/
theorem monoidal_limit (hp : p.IsSpherical) (g : G) :
    letI := s.tensorAction
    ∀ (F : R ⥤ R) [F.Monoidal]
      (c : ∀ V : C, γ.component k C g V → p.scalarDim k V ≠ 0 → (F ⟶ (T g⁻¹))),
      (∀ V hv dv, NatTrans.IsMonoidal (c V hv dv)) →
      (∀ V W hv dv hw dw A, ((c V hv dv).app A).f ≫ s.inclusion p hv A ≫
        transition p hv hw A ≫ s.projection p hw A = ((c W hw dw).app A).f) →
      ∃! u : F ⟶ (T g⁻¹), NatTrans.IsMonoidal u ∧ ∀ V hv dv, u = c V hv dv := by
  let := s.tensorAction
  intro F _ c hm hc
  obtain ⟨V,hv,dv⟩ := exists_anchor p hf g
  refine ⟨c V hv dv, ⟨hm V hv dv, ?_⟩, fun _ hu => hu.2 V hv dv⟩
  intro W hw dw
  apply NatTrans.ext
  funext A
  apply RelativeCenter.Hom.ext
  have h := hc V W hv dv hw dw A
  rwa [s.connecting p hp hv dv hw dw, Category.comp_id] at h

end RelativeTranslation
end CatLib.FusionGrading
