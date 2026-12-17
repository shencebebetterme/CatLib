/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:52:05 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjector
public import CatLib.FusionCategory.Center.Induction

/-! # Detecting fusion subcategories by central induction

The central induction of the unit represents natural endomorphisms of the
identity. The map representing a subcategory's support projector intertwines
the unit crossing at precisely the objects of the subcategory.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A map from the tensor unit intertwines the central crossings at a test object. -/
def IntertwinesUnitAt (Z : Center C) (f : 𝟙_ C ⟶ Z.1) (T : C) : Prop :=
  f ▷ T ≫ (Z.2.β T).hom = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ f

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "I" => centralInductionObj k (𝟙_ C)

/-- The end map corresponding to a natural endomorphism of the identity. -/
def unitEndMap (p : 𝟭 C ⟶ 𝟭 C) : 𝟙_ C ⟶ I.1 :=
  (inductionEndEquiv k _ _).symm {
    app T := (λ_ T).hom ≫ p.app T ≫ (ρ_ T).inv
    naturality X Y f := by
      change _ ◁ f ≫ _ = _ ≫ f ▷ _
      have h : f ≫ p.app Y = p.app X ≫ f := p.naturality f
      rw [leftUnitor_naturality_assoc, ← Category.assoc f, h, Category.assoc]
      erw [rightUnitor_inv_naturality f]
      simp }

theorem unitEndMap_evaluation (p : 𝟭 C ⟶ 𝟭 C) (T : C) :
    unitEndMap k p ▷ T ≫ (endEvaluation k (𝟙_ C)).app T = (λ_ T).hom ≫ p.app T ≫ (ρ_ T).inv := by
  rw [← inductionEndEquiv_app, unitEndMap, Equiv.apply_symm_apply]

/-- Linearity with respect to left tensoring by a test object is equivalent to
intertwining its crossing with central induction. -/
theorem unitEndMap_intertwines_iff (p : 𝟭 C ⟶ 𝟭 C) (T : C) :
    IntertwinesUnitAt I (unitEndMap k p) T ↔ ∀ U, p.app (T ⊗ U) = T ◁ p.app U := by
  let f := unitEndMap k p
  let ev := endEvaluation k (𝟙_ C)
  let L := f ▷ T ≫ (I.2.β T).hom
  let R := (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ f
  change L = R ↔ _
  have left (U : C) :
      L ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ ev.app U =
      (λ_ T).hom ▷ U ≫ p.app (T ⊗ U) ≫ T ◁ (ρ_ U).inv := by
    dsimp only [L, ev]
    rw [comp_whiskerRight, Category.assoc]
    erw [endCrossing_evaluation k (𝟙_ C) T U]
    calc
      _ = (α_ _ _ _).hom ≫ (f ▷ (T ⊗ U) ≫ (endEvaluation k (𝟙_ C)).app (T ⊗ U)) ≫
          (α_ _ _ _).hom := by monoidal
      _ = _ := by rw [unitEndMap_evaluation]; monoidal
  have right (U : C) :
      R ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ ev.app U =
      (λ_ T).hom ▷ U ≫ (T ◁ p.app U) ≫ T ◁ (ρ_ U).inv := by
    dsimp only [R]
    calc
      _ = (λ_ T).hom ▷ U ≫ (ρ_ T).inv ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ (f ▷ U ≫ ev.app U) := by monoidal
      _ = _ := by rw [unitEndMap_evaluation]; monoidal
  constructor
  · intro h U
    have e := (left U).symm.trans ((congrArg (fun g => g ▷ U ≫ (α_ _ _ _).hom ≫ T ◁ ev.app U) h).trans (right U))
    exact (cancel_mono (T ◁ (ρ_ U).inv)).mp ((cancel_epi ((λ_ T).hom ▷ U)).mp e)
  · intro h
    apply endEvaluation_detects k (𝟙_ C)
    intro U
    exact (left U).trans ((congrArg (fun a => (λ_ T).hom ▷ U ≫ a ≫ T ◁ (ρ_ U).inv) (h U)).trans (right U).symm)

/-- The support projector gives a map into central induction detecting membership
in any fusion subcategory, without a braiding on the ambient category. -/
theorem support_intertwines_iff (S : ClosedSimpleClasses k C) (T : C) :
    IntertwinesUnitAt I (unitEndMap k (simpleSupportProjector k S.mem)) T ↔ S.property T := by
  rw [unitEndMap_intertwines_iff]
  refine ⟨fun h => ?_, fun h U => S.supportProjector_tensor_left h U⟩
  apply (S.supportProjector_eq_id_iff T).mp
  let p := simpleSupportProjector k S.mem
  have hu := (S.supportProjector_eq_id_iff (𝟙_ C)).mpr (ObjectProperty.prop_unit _)
  have idT : p.app (T ⊗ 𝟙_ C) = 𝟙 _ := (h (𝟙_ C)).trans ((congrArg (T ◁ ·) hu).trans (whiskerLeft_id ..))
  have n := p.naturality (ρ_ T).hom
  change (ρ_ T).hom ≫ p.app T = p.app (T ⊗ 𝟙_ C) ≫ (ρ_ T).hom at n
  exact (cancel_epi (ρ_ T).hom).mp (by simpa only [idT, Category.id_comp, Category.comp_id] using n)

end
end CatLib.FusionCenter
