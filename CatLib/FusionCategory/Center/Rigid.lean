/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.TraceUnit

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! # Rigidity of the Drinfeld center

The half-braiding on a right dual is the mate of the inverse half-braiding on
the original object. Rigidity turns its natural tensor-compatible crossings into
isomorphisms, and the two central pairing morphisms satisfy the underlying triangles.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

section Lax

variable {A : C} (c : ∀ T : C, A ⊗ T ⟶ T ⊗ A)
    (nat : ∀ {T S : C} (f : T ⟶ S), A ◁ f ≫ c S = c T ≫ f ▷ A)
    (unit : c (𝟙_ C) = (ρ_ A).hom ≫ (λ_ A).inv)
    (hex : ∀ T S, c (T ⊗ S) = (α_ A T S).inv ≫ c T ▷ S ≫
      (α_ T A S).hom ≫ T ◁ c S ≫ (α_ T S A).inv)

/-- Bending the left-dual strand around a lax half-braiding gives its inverse. -/
def laxCrossingInv (T : C) [HasLeftDual T] : T ⊗ A ⟶ A ⊗ T :=
  (ρ_ _).inv ≫ (T ⊗ A) ◁ η_ (ᘁT) T ⊗≫ (T ◁ c (ᘁT)) ▷ T ⊗≫
    ε_ (ᘁT) T ▷ (A ⊗ T) ⊗≫ 𝟙 _

include nat unit hex in
theorem laxCrossing_hom_inv (T : C) [HasLeftDual T] :
    c T ≫ laxCrossingInv c T = 𝟙 _ := by
  let L := (ᘁT : C)
  have hn := nat (ε_ L T)
  calc
    _ = 𝟙 _ ⊗≫ (c T ▷ (𝟙_ C) ≫ (T ⊗ A) ◁ η_ L T) ⊗≫
        (T ◁ c L) ▷ T ⊗≫ ε_ L T ▷ (A ⊗ T) ⊗≫ 𝟙 _ := by dsimp [laxCrossingInv]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ η_ L T ⊗≫ (c (T ⊗ L) ≫ ε_ L T ▷ A) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hex]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (T ◁ η_ L T ⊗≫ ε_ L T ▷ T) ⊗≫ 𝟙 _ := by rw [← hn, unit]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

include nat unit hex in
theorem laxCrossing_inv_hom (T : C) [HasLeftDual T] :
    laxCrossingInv c T ≫ c T = 𝟙 _ := by
  let L := (ᘁT : C)
  have hn := nat (η_ L T)
  calc
    _ = 𝟙 _ ⊗≫ (T ⊗ A) ◁ η_ L T ⊗≫ (T ◁ c L) ▷ T ⊗≫
        (ε_ L T ▷ (A ⊗ T) ≫ (𝟙_ C) ◁ c T) ⊗≫ 𝟙 _ := by dsimp [laxCrossingInv]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (A ◁ η_ L T ≫ c (L ⊗ T)) ⊗≫ ε_ L T ▷ (T ⊗ A) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hex]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ η_ L T ⊗≫ ε_ L T ▷ T) ▷ A ⊗≫ 𝟙 _ := by rw [hn, unit]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- In a left-rigid category every unital lax half-braiding is a half-braiding. -/
def halfBraidingOfLax [LeftRigidCategory C] : HalfBraiding A where
  β T := ⟨c T, laxCrossingInv c T, laxCrossing_hom_inv c nat unit hex T,
    laxCrossing_inv_hom c nat unit hex T⟩
  naturality := nat
  monoidal := hex

end Lax

section Dual

variable {X D : C} [ExactPairing X D] (b : HalfBraiding X)

/-- The cap defining the crossing of the dual D past T. -/
def dualCrossingCap (T : C) : (D ⊗ T) ⊗ X ⟶ T :=
  (α_ D T X).hom ≫ D ◁ (b.β T).inv ≫ (α_ D X T).inv ≫ ε_ X D ▷ T ≫ (λ_ T).hom

/-- The mate of the inverse crossing on X is the crossing on its paired object D. -/
def dualCrossing (T : C) : D ⊗ T ⟶ T ⊗ D :=
  tensorRightHomEquiv (D ⊗ T) X D T (dualCrossingCap b T)

theorem dualCrossing_evaluation (T : C) :
    dualCrossing (D := D) b T ▷ X ≫ (α_ T D X).hom ≫ T ◁ ε_ X D ≫ (ρ_ T).hom =
      dualCrossingCap b T :=
  (tensorRightHomEquiv (D ⊗ T) X D T).symm_apply_apply _

private theorem inverse_crossing_natural {T S : C} (f : T ⟶ S) :
    f ▷ X ≫ (b.β S).inv = (b.β T).inv ≫ X ◁ f := by
  apply (cancel_epi (b.β T).hom).mp
  simp [← b.naturality_assoc]

private theorem inverse_crossing_tensor (T S : C) :
    (b.β (T ⊗ S)).inv = (α_ T S X).hom ≫ T ◁ (b.β S).inv ≫ (α_ T X S).inv ≫
      (b.β T).inv ▷ S ≫ (α_ X T S).hom := by
  apply (cancel_epi (b.β (T ⊗ S)).hom).mp
  rw [Iso.hom_inv_id, b.monoidal]
  simp [Category.assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]

theorem dualCrossing_natural {T S : C} (f : T ⟶ S) :
    D ◁ f ≫ dualCrossing b S = dualCrossing b T ≫ f ▷ D := by
  apply (tensorRightHomEquiv (D ⊗ T) X D S).symm.injective
  rw [tensorRightHomEquiv_symm_naturality, dualCrossing, Equiv.symm_apply_apply,
    dualCrossing, ← tensorRightHomEquiv_naturality, Equiv.symm_apply_apply]
  dsimp [dualCrossingCap]
  calc
    _ = 𝟙 _ ⊗≫ D ◁ (f ▷ X ≫ (b.β S).inv) ⊗≫ ε_ X D ▷ S ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D ◁ (b.β T).inv ⊗≫ ((D ⊗ X) ◁ f ≫ ε_ X D ▷ S) ⊗≫ 𝟙 _ := by
      rw [inverse_crossing_natural]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem dualCrossing_unit :
    dualCrossing (D := D) b (𝟙_ C) = (ρ_ D).hom ≫ (λ_ D).inv := by
  apply (tensorRightHomEquiv (D ⊗ 𝟙_ C) X D (𝟙_ C)).symm.injective
  rw [dualCrossing, Equiv.symm_apply_apply]
  have hu : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
    apply (cancel_epi (b.β (𝟙_ C)).hom).mp
    rw [Iso.hom_inv_id, show (b.β (𝟙_ C)).hom = _ from halfBraiding_unit (⟨X, b⟩ : Center C)]
    simp
  dsimp [dualCrossingCap, tensorRightHomEquiv]
  rw [hu]; monoidal

theorem dualCrossing_monoidal (T S : C) :
    dualCrossing (D := D) b (T ⊗ S) = (α_ D T S).inv ≫ dualCrossing b T ▷ S ≫
      (α_ T D S).hom ≫ T ◁ dualCrossing b S ≫ (α_ T S D).inv := by
  apply (tensorRightHomEquiv (D ⊗ (T ⊗ S)) X D (T ⊗ S)).symm.injective
  rw [dualCrossing, Equiv.symm_apply_apply]
  symm
  calc
    _ = 𝟙 _ ⊗≫ dualCrossing (D := D) b T ▷ (S ⊗ X) ⊗≫
        T ◁ (dualCrossing b S ▷ X ≫ (α_ S D X).hom ≫ S ◁ ε_ X D ≫ (ρ_ S).hom) ⊗≫ 𝟙 _ := by
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]; monoidal
    _ = 𝟙 _ ⊗≫ (dualCrossing b T ▷ (S ⊗ X) ≫ (T ⊗ D) ◁ (b.β S).inv) ⊗≫
        T ◁ (ε_ X D ▷ S) ⊗≫ 𝟙 _ := by rw [dualCrossing_evaluation]; dsimp [dualCrossingCap]; monoidal
    _ = 𝟙 _ ⊗≫ (D ⊗ T) ◁ (b.β S).inv ⊗≫
        (dualCrossing b T ▷ X ≫ (α_ T D X).hom ≫ T ◁ ε_ X D ≫ (ρ_ T).hom) ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [dualCrossing_evaluation]; dsimp [dualCrossingCap]; rw [inverse_crossing_tensor]; monoidal

/-- The half-braiding induced on the right-hand member of an exact pairing. -/
def dualHalfBraiding [LeftRigidCategory C] : HalfBraiding D :=
  halfBraidingOfLax (dualCrossing b) (dualCrossing_natural b) (dualCrossing_unit b) (dualCrossing_monoidal b)

/-- The cap intertwines the crossing on D ⊗ X with the unit crossing. -/
theorem dualCrossing_cap_central (T : C) :
    ε_ X D ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv =
      ((α_ D X T).hom ≫ D ◁ (b.β T).hom ≫ (α_ D T X).inv ≫
        dualCrossing b T ▷ X ≫ (α_ T D X).hom) ≫ T ◁ ε_ X D := by
  apply (cancel_mono (ρ_ T).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, dualCrossing_evaluation]
  dsimp [dualCrossingCap]
  simp [← whiskerLeft_comp_assoc]

/-- The cup intertwines the unit crossing with the crossing on X ⊗ D. -/
theorem dualCrossing_cup_central (T : C) :
    η_ X D ▷ T ≫ (α_ X D T).hom ≫ X ◁ dualCrossing b T ≫ (α_ X T D).inv ≫
      (b.β T).hom ▷ D ≫ (α_ T X D).hom =
    ((λ_ T).hom ≫ (ρ_ T).inv) ≫ T ◁ η_ X D := by
  apply (cancel_mono (α_ T X D).inv).mp
  apply (tensorRightHomEquiv ((𝟙_ C) ⊗ T) X D (T ⊗ X)).symm.injective
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ η_ X D ▷ (T ⊗ X) ⊗≫ X ◁ (dualCrossing (D := D) b T ▷ X) ⊗≫
        ((b.β T).hom ▷ (D ⊗ X) ≫ (T ⊗ X) ◁ ε_ X D) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X D ▷ (T ⊗ X) ⊗≫ X ◁ (dualCrossing (D := D) b T ▷ X ≫ (α_ T D X).hom ≫
        T ◁ ε_ X D ≫ (ρ_ T).hom) ⊗≫ (b.β T).hom := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X D ▷ (T ⊗ X) ≫ (X ⊗ D) ◁ (b.β T).inv) ⊗≫
        (X ◁ ε_ X D) ▷ T ⊗≫ (b.β T).hom := by rw [dualCrossing_evaluation]; dsimp [dualCrossingCap]; monoidal
    _ = 𝟙 _ ⊗≫ (b.β T).inv ⊗≫ (η_ X D ▷ X ⊗≫ X ◁ ε_ X D) ▷ T ⊗≫ (b.β T).hom := by
      rw [← whisker_exchange]; monoidal
    _ = (λ_ T).hom ▷ X := by
      rw [ExactPairing.evaluation_coevaluation'']
      calc
        _ = 𝟙 _ ⊗≫ ((b.β T).inv ≫ (b.β T).hom) ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η_ X D ▷ X ⊗≫ X ◁ ε_ X D) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = _ := by monoidal

end Dual

/-- An ambient pairing with a central object lifts to an exact pairing in the center. -/
@[instance_reducible] def centerExactPairing [LeftRigidCategory C] (Z : Center C) (D : C) [ExactPairing Z.1 D] :
    ExactPairing Z (⟨D, dualHalfBraiding Z.2⟩ : Center C) where
  coevaluation' := ⟨η_ Z.1 D, fun T => dualCrossing_cup_central Z.2 T⟩
  evaluation' := ⟨ε_ Z.1 D, fun T => dualCrossing_cap_central Z.2 T⟩
  coevaluation_evaluation' := by
    apply Center.ext
    simpa only [Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
      Center.associator_inv_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f] using
      ExactPairing.coevaluation_evaluation Z.1 D
  evaluation_coevaluation' := by
    apply Center.ext
    simpa only [Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
      Center.associator_hom_f, Center.leftUnitor_hom_f, Center.rightUnitor_inv_f] using
      ExactPairing.evaluation_coevaluation Z.1 D

/-- Right duals in the center have the ambient right dual as underlying object. -/
@[instance_reducible] def centerRightRigid [RigidCategory C] : RightRigidCategory (Center C) where
  rightDual Z := {
    rightDual := ⟨(Z.1ᘁ : C), dualHalfBraiding Z.2⟩
    exact := centerExactPairing Z (Z.1ᘁ) }

/-- Rigidity of the center of a rigid monoidal category. The braiding of the center
supplies left duals from the right duals just constructed. -/
@[instance_reducible] def centerRigid [RigidCategory C] : RigidCategory (Center C) := by
  letI := centerRightRigid (C := C)
  exact BraidedCategory.rigidCategoryOfRightRigidCategory

end CatLib.FusionCenter
