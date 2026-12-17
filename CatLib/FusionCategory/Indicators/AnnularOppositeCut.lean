/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:53:21 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedWindingTrace
public import CatLib.FusionCategory.Indicators.HigherIndicatorFormula

/-! # Closing an annular test on its opposite side -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Apply a test to the physical output and close its other strand on the left. -/
def annularTransferLeft (p : PivotalStructure C) {X V : C} (K : X ⊗ V ⟶ V ⊗ X)
    (Z : Center C) (f : Z.1 ⟶ X) : Z.1 ⟶ X :=
  let D := (Vᘁ : C)
  𝟙 Z.1 ⊗≫ Z.1 ◁ rotationCup p V ⊗≫ (Z.2.β D).hom ▷ V ⊗≫ (D ◁ f) ▷ V ⊗≫
    D ◁ K ⊗≫ ε_ V D ▷ X ⊗≫ 𝟙 X

/-- Closing against a vector with trivial input. -/
def annularVectorLeft (p : PivotalStructure C) {S V : C} (K : S ⊗ V ⟶ V ⊗ S)
    (a : 𝟙_ C ⟶ S) : 𝟙_ C ⟶ S :=
  let D := (Vᘁ : C)
  rotationCup p V ⊗≫ (D ◁ a) ▷ V ⊗≫ D ◁ K ⊗≫ ε_ V D ▷ S ⊗≫ 𝟙 S

/-- Sliding the external coevaluation along the left closure turns its
half-braiding into the crossing in the central test. -/
theorem externalVector_annularTransferLeft (p : PivotalStructure C) (W : Center C) {X V : C}
    (K : X ⊗ V ⟶ V ⊗ X) (f : (W.1ᘁ : C) ⟶ X) :
    externalVector W (annularTransferLeft p K (Wᘁ : Center C) f) =
      annularVectorLeft p (centralTest W K) (externalVector W f) := by
  let Z := (Wᘁ : Center C)
  let c := η_ W.1 (W.1ᘁ : C)
  let D := (Vᘁ : C)
  let cup := rotationCup p V
  let cap := ε_ V D
  let tail (h : D ⟶ W.1 ⊗ (D ⊗ Z.1)) : 𝟙_ C ⟶ W.1 ⊗ X :=
    cup ⊗≫ h ▷ V ⊗≫ (W.1 ◁ (D ◁ f)) ▷ V ⊗≫ W.1 ◁ (D ◁ K) ⊗≫ W.1 ◁ (cap ▷ X) ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (c ▷ (𝟙_ C) ≫ (W.1 ⊗ (W.1ᘁ : C)) ◁ cup) ⊗≫
        (W.1 ◁ (Z.2.β D).hom) ▷ V ⊗≫ (W.1 ◁ (D ◁ f)) ▷ V ⊗≫ W.1 ◁ (D ◁ K) ⊗≫
        W.1 ◁ (cap ▷ X) ⊗≫ 𝟙 _ := by dsimp only [externalVector,annularTransferLeft,c,cup,cap,D]; monoidal
    _ = tail (𝟙 D ⊗≫ c ▷ D ⊗≫ W.1 ◁ (Z.2.β D).hom ⊗≫ 𝟙 _) := by
      rw [←whisker_exchange c cup]; dsimp only [tail]; monoidal
    _ = tail (𝟙 D ⊗≫ D ◁ c ⊗≫ (W.2.β D).inv ▷ Z.1 ⊗≫ 𝟙 _) :=
      congrArg tail (coevaluation_halfBraiding W D).symm
    _ = cup ⊗≫ (D ◁ c) ▷ V ⊗≫
        ((W.2.β D).inv ▷ (W.1ᘁ : C) ≫ (W.1 ⊗ D) ◁ f) ▷ V ⊗≫ W.1 ◁ (D ◁ K) ⊗≫ W.1 ◁ (cap ▷ X) ⊗≫ 𝟙 _ := by
      dsimp only [tail]; monoidal
    _ = cup ⊗≫ (D ◁ c) ▷ V ⊗≫ ((D ⊗ W.1) ◁ f) ▷ V ⊗≫
        ((W.2.β D).inv ▷ (X ⊗ V) ≫ (W.1 ⊗ D) ◁ K) ⊗≫ W.1 ◁ (cap ▷ X) ⊗≫ 𝟙 _ := by
      rw [←whisker_exchange (W.2.β D).inv f]; monoidal
    _ = cup ⊗≫ (D ◁ c) ▷ V ⊗≫ ((D ⊗ W.1) ◁ f) ▷ V ⊗≫ (D ⊗ W.1) ◁ K ⊗≫
        (𝟙 ((D ⊗ W.1) ⊗ V) ⊗≫ (W.2.β D).inv ▷ V ⊗≫ W.1 ◁ cap ⊗≫ 𝟙 W.1) ▷ X ⊗≫ 𝟙 _ := by
      rw [←whisker_exchange (W.2.β D).inv K]; monoidal
    _ = _ := by
      rw [halfBraiding_cap W cap]
      dsimp only [annularVectorLeft,centralTest,externalVector,c,D,cap,cup]; monoidal

section Fusion
variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    (p : PivotalStructure C) (hs : p.IsSpherical)

/-- The opposite annular closure acts linearly on the multiplicity space. -/
def annularTransferLeftLinear {X V : C} (K : X ⊗ V ⟶ V ⊗ X) (Z : Center C) :
    Module.End ℂ (Z.1 ⟶ X) where
  toFun := annularTransferLeft p K Z
  map_add' f g := by simp [annularTransferLeft,monoidalComp,Preadditive.add_comp,Preadditive.comp_add]
  map_smul' c f := by simp [annularTransferLeft,monoidalComp,Linear.smul_comp,Linear.comp_smul]

include hs in
private theorem annular_rankOne {S V : C} (K : S ⊗ V ⟶ V ⊗ S) (a : 𝟙_ C ⟶ S) (b : S ⟶ 𝟙_ C) :
    pivotalEndTrace p ((V ◁ b ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a ▷ V) ≫ K) = annularVectorLeft p K a ≫ b := by
  let h := (λ_ V).inv ≫ a ▷ V ≫ K
  let g := V ◁ b ≫ (ρ_ V).hom
  have eq : pivotalEndTrace p (g ≫ h) = pivotalEndTrace p (h ≫ g) := pivotalEndTrace_cyclic p g h
  calc
    _ = pivotalEndTrace p (h ≫ g) := by simpa [g,h] using eq
    _ = rotationCup p V ⊗≫ ((Vᘁ : C) ◁ a) ▷ V ⊗≫ (Vᘁ : C) ◁ K ⊗≫
        (((Vᘁ : C) ⊗ V) ◁ b ≫ ε_ V (Vᘁ : C) ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [sphericalTrace p hs]; dsimp only [h,g]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [annularVectorLeft]; monoidal

include hs in
/-- The trace on the second cut of a general annular test is the ordinary
linear trace of its opposite closure at the dual external label. -/
theorem annular_opposite_cut [Fintype (SimpleClass C)] {X V : C} (W : Center C) (K : X ⊗ V ⟶ V ⊗ X) :
    pivotalEndTrace p ((unitFamily ℂ V).app (W.1 ⊗ X) ≫ centralTest W K) =
      LinearMap.trace ℂ _ (annularTransferLeftLinear p K (Wᘁ : Center C)) • 𝟙 (𝟙_ C) := by
  let := FusionCategory.ofExisting ℂ C
  let Z := (Wᘁ : Center C)
  let E := externalVectorEquiv ℂ W X
  let R := annularTransferLeftLinear p K Z
  obtain ⟨m,a,b,frame,family⟩ := unitFamily_resolution ℂ (W.1 ⊗ X)
  have ev (j) : E.conj R (a j) = annularVectorLeft p (centralTest W K) (a j) := by
    change E (R (E.symm (a j))) = _
    have e : externalVector W (E.symm (a j)) = a j := (externalVectorEquiv_apply ℂ W _).symm.trans (E.apply_symm_apply _)
    exact (externalVectorEquiv_apply ℂ W _).trans ((externalVector_annularTransferLeft p W K _).trans (congrArg _ e))
  rw [family,Preadditive.sum_comp,pivotalEndTrace_sum]
  simp_rw [annular_rankOne p hs,←ev]
  rw [rotationTrace_frame a b frame,LinearMap.trace_conj']
  rfl
end Fusion
end CatLib.FusionCenter
