/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherIndicatorTrace
public import CatLib.FusionCategory.Indicators.HigherCyclicRotation
public import CatLib.TensorCategory.Pivotal.PairedTrace

/-! # The trace pairing for a rotation of the induction end

On the opposite side of the pivotal trace pairing, one cut rotation
removes the last evaluation and reinserts its coevaluation.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

private theorem pivotal_return (p : PivotalStructure C)
    (hp : p.iso.app (𝟙_ C) = doubleDualUnit) (V : C) :
    let T := (Vᘁ : C)
    let B := (Tᘁ : C)
    𝟙 B ⊗≫ η_ V T ▷ B ⊗≫ V ◁ pivotalCap p T ⊗≫ 𝟙 V =
      p.iso.inv.app V := by
  intro T B
  let g : B ⟶ V := p.iso.inv.app V
  have h : pivotalCap p T = T ◁ g ≫ ε_ V T := by
    unfold pivotalCap
    rw [pivotal_dual_component p hp V]
    exact rightAdjointMate_comp_evaluation g
  rw [h]
  calc
    _ = 𝟙 B ⊗≫ (η_ V T ▷ B ≫ (V ⊗ T) ◁ g) ⊗≫ V ◁ ε_ V T ⊗≫ 𝟙 V := by monoidal
    _ = g ⊗≫ (η_ V T ▷ V ⊗≫ V ◁ ε_ V T) ⊗≫ 𝟙 V := by rw [← whisker_exchange]; monoidal
    _ = g := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The map paired with a single rotation of an end family. -/
def extendRotationTest {A V S : C} (u : S ⊗ V ⟶ A ⊗ S) :
    (S ⊗ (Vᘁ : C)) ⊗ V ⟶ A ⊗ (S ⊗ (Vᘁ : C)) :=
  𝟙 _ ⊗≫ S ◁ ε_ V (Vᘁ : C) ⊗≫ S ◁ η_ V (Vᘁ : C) ⊗≫ u ▷ (Vᘁ : C) ⊗≫ 𝟙 _

/-- Moving a cut rotation from the family to the test uses only
evaluation and coevaluation in the extension of the test. -/
theorem rotateEndValue_trace (p : PivotalStructure C) (hp : p.iso.app (𝟙_ C) = doubleDualUnit)
    {A V S : C} (F : A ⊗ (S ⊗ (Vᘁ : C)) ⟶ (S ⊗ (Vᘁ : C)) ⊗ V) (u : S ⊗ V ⟶ A ⊗ S) :
    pivotalEndTrace p (rotateEndValue p S F ≫ u) =
      pivotalEndTrace p (F ≫ extendRotationTest u) := by
  let L := A ⊗ S
  let T := (Vᘁ : C)
  let B := (Tᘁ : C)
  let cap := pivotalCap p T
  let v := (α_ A S T).hom ≫ F ≫ extendRotationTest u ≫ (α_ A S T).inv
  have cv : pivotalEndTrace p v = pivotalEndTrace p (F ≫ extendRotationTest u) := by
    dsimp only [v]
    rw [pivotalEndTrace_cyclic]
    simp
  have close :
      (𝟙 L ⊗≫ L ◁ η_ T B ⊗≫ v ▷ B ⊗≫ L ◁ cap ⊗≫ 𝟙 L) = rotateEndValue p S F ≫ u := by
    calc
      _ = 𝟙 L ⊗≫ L ◁ η_ T B ⊗≫ F ▷ B ⊗≫ (S ◁ ε_ V T) ▷ B ⊗≫
        (S ◁ η_ V T) ▷ B ⊗≫ (u ▷ (T ⊗ B) ≫ L ◁ cap) ⊗≫ 𝟙 L := by
        dsimp only [v, extendRotationTest, L, T, B]
        monoidal
      _ = 𝟙 L ⊗≫ L ◁ η_ T B ⊗≫ F ▷ B ⊗≫ (S ◁ ε_ V T) ▷ B ⊗≫
        S ◁ (𝟙 B ⊗≫ η_ V T ▷ B ⊗≫ V ◁ cap ⊗≫ 𝟙 V) ⊗≫ u := by
        rw [← whisker_exchange]
        dsimp only [L]
        monoidal
      _ = _ := by
        rw [show (𝟙 B ⊗≫ η_ V T ▷ B ⊗≫ V ◁ cap ⊗≫ 𝟙 V) = p.iso.inv.app V from pivotal_return p hp V]
        dsimp only [rotateEndValue, tensorRightHomEquiv, Equiv.coe_fn_mk, L, T, B]
        monoidal
  rw [← cv]
  change _ = (leftQuantumTrace (v ≫ p.iso.hom.app (L ⊗ T))).asHom
  rw [pivotalTrace_close_right]
  calc
    _ = η_ L (Lᘁ : C) ≫ (rotateEndValue p S F ≫ u) ▷ (Lᘁ : C) ≫ pivotalCap p L := by
      change η_ L (Lᘁ : C) ≫ ((rotateEndValue p S F ≫ u) ≫ p.iso.hom.app L) ▷ (Lᘁ : C) ≫ _ = _
      rw [comp_whiskerRight, Category.assoc]; rfl
    _ = _ := by rw [← close]; dsimp only [L, T, B, cap, pivotalCap]; monoidal

/-- A test which cuts the last T against V and creates the first T next to V. -/
def wordRotationTest (V : C) {S U : C} (tail : S ⟶ U ⊗ (Vᘁ : C)) (head : (Vᘁ : C) ⊗ U ⟶ S) :
    S ⊗ V ⟶ V ⊗ S :=
  𝟙 _ ⊗≫ tail ▷ V ⊗≫ U ◁ ε_ V (Vᘁ : C) ⊗≫ η_ V (Vᘁ : C) ▷ U ⊗≫ V ◁ head ⊗≫ 𝟙 _

/-- Append a factor to a word, then move its left cut one place. -/
def extendedHead (T : C) {S U : C} (tail : S ⟶ U ⊗ T) (head : T ⊗ U ⟶ S) :
    T ⊗ S ⟶ S ⊗ T :=
  T ◁ tail ≫ (α_ T U T).inv ≫ head ▷ T

/-- The two inner bends created by extending a word test cancel. -/
theorem extendRotationTest_word (V : C) {S U : C} (tail : S ⟶ U ⊗ (Vᘁ : C))
    (head : (Vᘁ : C) ⊗ U ⟶ S) :
    extendRotationTest (wordRotationTest V tail head) =
      wordRotationTest V (𝟙 (S ⊗ (Vᘁ : C))) (extendedHead (Vᘁ : C) tail head) := by
  let T := (Vᘁ : C)
  calc
    _ = 𝟙 _ ⊗≫ S ◁ ε_ V T ⊗≫ (S ◁ η_ V T ≫ tail ▷ (V ⊗ T)) ⊗≫ (U ◁ ε_ V T) ▷ T ⊗≫
      (η_ V T ▷ U) ▷ T ⊗≫ (V ◁ head) ▷ T ⊗≫ 𝟙 (V ⊗ (S ⊗ T)) := by
      dsimp only [extendRotationTest, wordRotationTest, T]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ ε_ V T ⊗≫ tail ⊗≫ U ◁ (T ◁ η_ V T ⊗≫ ε_ V T ▷ T) ⊗≫
      η_ V T ▷ (U ⊗ T) ⊗≫ (V ◁ head) ▷ T ⊗≫ 𝟙 (V ⊗ (S ⊗ T)) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ S ◁ ε_ V T ⊗≫ ((𝟙_ C) ◁ tail ≫ η_ V T ▷ (U ⊗ T)) ⊗≫
      (V ◁ head) ▷ T ⊗≫ 𝟙 (V ⊗ (S ⊗ T)) := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [wordRotationTest, extendedHead, T]; monoidal

/-- Transport a test through successive rotations. -/
def iterateRotationTest {A V : C} : (n : ℕ) → (S : C) → (S ⊗ V ⟶ A ⊗ S) →
    (appendTensor (Vᘁ : C) n S ⊗ V ⟶ A ⊗ appendTensor (Vᘁ : C) n S)
  | 0, _, u => u
  | n+1, S, u => iterateRotationTest n (S ⊗ (Vᘁ : C)) (extendRotationTest u)

theorem iterateEndRotation_trace (p : PivotalStructure C) (hp : p.iso.app (𝟙_ C) = doubleDualUnit)
    {A V : C} (n : ℕ) (S : C)
    (F : A ⊗ appendTensor (Vᘁ : C) n S ⟶ appendTensor (Vᘁ : C) n S ⊗ V) (u : S ⊗ V ⟶ A ⊗ S) :
    pivotalEndTrace p (iterateEndRotation p n S F ≫ u) = pivotalEndTrace p (F ≫ iterateRotationTest n S u) := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih => exact (rotateEndValue_trace p hp _ u).trans (ih _ _ _)

end CatLib
