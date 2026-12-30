/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:48:18 +08:00
-/
module

public import CatLib.FusionCategory.Center.CounitSection

/-! # The unit projector for central induction

Acting by the canonical section supported on the unit projects a
central lift onto that component. For multiplication of the induced
unit this is the rank-one projector onto its counit summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [Fintype (SimpleClass C)]

local notation "U" => (𝟙_ C)
local notation "A" => centralInductionObj k (𝟙_ C)
local notation "s" => endCounitSection k (𝟙_ C)
local notation "δ" => endCounit k (𝟙_ C)


private theorem end_at_unit {Y V : C} (f : Y ⟶ inductionEnd V) :
    (inductionEndEquiv k Y V f).app (U) =
      (ρ_ Y).hom ≫ f ≫ endCounit k V ≫ (λ_ V).inv := by
  rw [inductionEndEquiv_app]
  rw [endCounit, Category.assoc (ρ_ _).inv, rightUnitor_inv_naturality_assoc]
  simp [endEvaluation]

private theorem tensor_crossing_zero (Z : Center C) {V X : C} (f : Z.1 ⟶ V)
    (hs : (s) ▷ X ≫ ((A).2.β X).hom ≫ X ◁ (δ) = 0) :
    ((s) ▷ Z.1) ▷ X ≫ (((A) ⊗ Z).2.β X).hom ≫
      X ◁ (((δ) ⊗ₘ f) ≫ (λ_ V).hom) = 0 := by
  calc
    _ = (α_ (U) Z.1 X).hom ≫ (U) ◁ (Z.2.β X).hom ≫ (α_ (U) X Z.1).inv ≫
        ((s) ▷ X ≫ ((A).2.β X).hom ≫ X ◁ (δ)) ▷ Z.1 ≫
        (α_ X (U) Z.1).hom ≫ X ◁ ((U) ◁ f) ≫ X ◁ (λ_ V).hom := by
          simp only [Center.tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
            whiskerRightIso_hom, tensorHom_def, Category.assoc]
          erw [associator_naturality_left_assoc (s), ← whisker_exchange_assoc (s) (Z.2.β X).hom]
          monoidal
    _ = 0 := by rw [hs]; simp

/-- Inserting the unit-supported section into the first input of the
central transpose of a tensor product kills all nonunit components. -/
theorem endCounitSection_action (Z : Center C) {V : C} (f : Z.1 ⟶ V)
    (m : (A) ⊗ Z ⟶ centralInductionObj k V)
    (hm : m.f ≫ endCounit k V = ((δ) ⊗ₘ f) ≫ (λ_ V).hom) :
    (s) ▷ Z.1 ≫ m.f = (λ_ Z.1).hom ≫ f ≫ endCounitSection k V := by
  let L := inductionEndEquiv k ((U) ⊗ Z.1) V ((s) ▷ Z.1 ≫ m.f)
  let R := inductionEndEquiv k ((U) ⊗ Z.1) V
    ((λ_ Z.1).hom ≫ f ≫ endCounitSection k V)
  apply (inductionEndEquiv k ((U) ⊗ Z.1) V).injective
  apply (natTransSimpleEquiv k _ _).injective
  funext i
  change L.app i.rep = R.app i.rep
  by_cases hi : i = fusionUnitClass k
  · subst i
    have one : L.app (U) = R.app (U) := by
      dsimp only [L,R]
      rw [end_at_unit,end_at_unit, ← Category.assoc (_ ≫ m.f),
        ← Category.assoc (_ ≫ f ≫ endCounitSection k V)]
      congr 2
      rw [Category.assoc,hm,Category.assoc (λ_ _).hom,
        Category.assoc f,endCounitSection_counit,Category.comp_id,tensorHom_def,
        Category.assoc ((δ) ▷ Z.1),← Category.assoc ((s) ▷ Z.1), ← comp_whiskerRight,
        endCounitSection_counit, id_whiskerRight,Category.id_comp,leftUnitor_naturality]
    let e := fusionUnitClassRepIso (C := C) k
    apply (cancel_mono (e.hom ▷ V)).mp
    exact (L.naturality e.hom).symm.trans
      ((congrArg (((U) ⊗ Z.1) ◁ e.hom ≫ ·) one).trans (R.naturality e.hom))
  have hs : (s) ▷ i.rep ≫ ((A).2.β i.rep).hom ≫ i.rep ◁ (δ) = 0 := by
    rw [crossing_endCounit k (A).2 (endCrossing_evaluation k (U)), ← inductionEndEquiv_app,
      endCounitSection,Equiv.apply_symm_apply,unitFamily_app_other k _ _ (by simpa using hi)]
  have l : L.app i.rep = 0 := by
    dsimp only [L]
    rw [inductionEndEquiv_app, comp_whiskerRight,Category.assoc,
      ← crossing_endCounit k (centralInductionObj k V).2 (endCrossing_evaluation k V),
      ← Category.assoc (m.f ▷ _), m.comm, Category.assoc, ← whiskerLeft_comp,hm]
    exact tensor_crossing_zero k Z f hs
  have r : R.app i.rep = 0 := by
    dsimp only [R]
    rw [← Category.assoc, inductionEndEquiv_precomp]
    simp [endCounitSection,unitFamily_app_other k V i.rep (by simpa using hi)]
  exact l.trans r.symm

end CatLib.FusionCenter
