/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherTracePairing
public import CatLib.FusionCategory.Indicators.HigherRotationPeriod

/-! # Reassociating the two cuts of an iterated trace

The trace recurrence appends factors on the right. Its two cuts are
identified here with the standard concatenation maps on tensor powers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

private def appendOne (T : C) : (m : ℕ) → tensorPowerObject T m ⊗ T ≅ tensorPowerObject T (m+1)
  | 0 => λ_ T ≪≫ (ρ_ T).symm
  | m+1 => α_ _ _ _ ≪≫ whiskerLeftIso T (appendOne T m)

private theorem cast_succ (T : C) {a b : ℕ} (h : a=b) :
    eqToHom (congrArg (tensorPowerObject T) (congrArg Nat.succ h)) =
      T ◁ eqToHom (congrArg (tensorPowerObject T) h) := by subst b; simp [tensorPowerObject]

private theorem appendOne_cut (T : C) (m : ℕ) :
    (whiskerLeftIso (tensorPowerObject T m) (ρ_ T).symm ≪≫ powerCut T m 1 (m+1) (by omega)).hom =
      (appendOne T m).hom := by
  induction m with
  | zero =>
    dsimp only [powerCut, appendOne, tensorPowerObject, tensorPowerConcat, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, eqToIso.hom]
    simp only [eqToHom_refl, Category.comp_id]
    exact leftUnitor_naturality (ρ_ T).inv
  | succ m ih =>
    let q : 1+m = m+1 := by omega
    have cast := cast_succ T q
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, powerCut, eqToIso.hom] at ih ⊢
    change _ ≫ ((α_ _ _ _).hom ≫ T ◁ (tensorPowerConcat T m 1).hom) ≫
      eqToHom (congrArg (tensorPowerObject T) (congrArg Nat.succ q)) = _
    rw [cast]
    change _ = (α_ _ _ _).hom ≫ T ◁ (appendOne T m).hom
    rw [← ih]
    monoidal

private theorem prependOne_cut (T : C) (m : ℕ) :
    (powerCut T 1 m (m+1) rfl).hom = (ρ_ T).hom ▷ tensorPowerObject T m := by
  simp only [powerCut, tensorPowerConcat, tensorPowerObject, Iso.trans_hom, whiskerLeftIso_hom,
    eqToIso.hom, eqToHom_refl, Category.comp_id]
  monoidal

variable [RigidCategory C]

private theorem wordTest_slide (V : C) {S U W : C} (t : S ⟶ U ⊗ (Vᘁ : C)) (f : U ⟶ W)
    (h : (Vᘁ : C) ⊗ W ⟶ S) :
    wordRotationTest V (t ≫ f ▷ (Vᘁ : C)) h = wordRotationTest V t ((Vᘁ : C) ◁ f ≫ h) := by
  let T := (Vᘁ : C)
  calc
    _ = 𝟙 _ ⊗≫ t ▷ V ⊗≫ (f ▷ (T ⊗ V) ≫ W ◁ ε_ V T) ⊗≫ η_ V T ▷ W ⊗≫ V ◁ h ⊗≫ 𝟙 _ := by
      dsimp only [wordRotationTest, T]; monoidal
    _ = 𝟙 _ ⊗≫ t ▷ V ⊗≫ U ◁ ε_ V T ⊗≫ ((𝟙_ C) ◁ f ≫ η_ V T ▷ W) ⊗≫ V ◁ h ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; dsimp only [wordRotationTest, T]; monoidal

private theorem iterate_cut (V : C) (n k : ℕ) {S : C} (e : S ≅ tensorPowerObject (Vᘁ : C) (k+1)) :
    let T := (Vᘁ : C)
    let u := wordRotationTest V (e.hom ≫ (appendOne T k).inv) e.inv
    ∃ (m : ℕ) (d : appendTensor T n S ≅ tensorPowerObject T (m+1)), m=k+n ∧
      iterateRotationTest n S u = wordRotationTest V (d.hom ≫ (appendOne T m).inv) d.inv := by
  intro T u
  induction n generalizing k S with
  | zero => exact ⟨k, e, rfl, rfl⟩
  | succ n ih =>
    let d := whiskerRightIso e T ≪≫ appendOne T (k+1)
    have step : extendRotationTest u = wordRotationTest V (d.hom ≫ (appendOne T (k+1)).inv) d.inv := by
      dsimp only [u]
      rw [extendRotationTest_word]
      have t : d.hom ≫ (appendOne T (k+1)).inv = 𝟙 (S ⊗ T) ≫ (e.hom ▷ T) := by simp [d]
      rw [t, wordTest_slide]
      congr 1
      dsimp only [extendedHead, d, appendOne, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
      simp only [whiskerLeft_comp, Category.assoc]
      rfl
    obtain ⟨m, v, hm, hv⟩ := ih (k+1) d
    refine ⟨m, v, by omega, ?_⟩
    change iterateRotationTest n (S ⊗ T) (extendRotationTest u) = _
    rw [step]
    exact hv

/-- The two cuts in the iterated pivotal test agree with the canonical
first-letter and last-letter cuts used to define cyclic rotation. -/
theorem iterated_rotation_coordinates (V : C) (n : ℕ) :
    let T := (Vᘁ : C)
    let S := appendTensor T n T
    let U := tensorPowerObject T n
    ∃ (e : S ≅ tensorPowerObject T (n+1)) (tail : S ≅ U ⊗ T) (head : T ⊗ U ≅ S),
      iterateRotationTest n T (ε_ V T ≫ η_ V T) = wordRotationTest V tail.hom head.hom ∧
      tail ≪≫ whiskerLeftIso U (ρ_ T).symm ≪≫ powerCut T n 1 (n+1) (by omega) = e ∧
      whiskerRightIso (ρ_ T) U ≪≫ head ≪≫ e = powerCut T 1 n (n+1) rfl := by
  intro T S U
  obtain ⟨m, e, hm, h⟩ := iterate_cut V n 0 (S := T) (ρ_ T).symm
  rw [Nat.zero_add] at hm
  subst m
  have initial : wordRotationTest V ((ρ_ T).inv ≫ (appendOne T 0).inv) (ρ_ T).hom = ε_ V T ≫ η_ V T := by
    dsimp only [appendOne, wordRotationTest, Iso.trans_inv, Iso.symm_inv, T]
    monoidal
  refine ⟨e, e ≪≫ (appendOne T n).symm, e.symm, ?_, ?_, ?_⟩
  · change iterateRotationTest n T (wordRotationTest V ((ρ_ T).inv ≫ (appendOne T 0).inv) (ρ_ T).hom) =
        wordRotationTest V (e.hom ≫ (appendOne T n).inv) e.inv at h
    rw [initial] at h
    exact h
  · apply Iso.ext
    change (e.hom ≫ (appendOne T n).inv) ≫ (whiskerLeftIso U (ρ_ T).symm ≪≫ powerCut T n 1 (n+1) _).hom = _
    rw [appendOne_cut]
    simp
  · apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, whiskerRightIso_hom, prependOne_cut]
    rfl

end CatLib
