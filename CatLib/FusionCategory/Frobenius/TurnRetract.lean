/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:19:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TurnNaturality
public import CatLib.FusionCategory.Frobenius.OperatorSubspace
public import CatLib.FusionCategory.Frobenius.CutOperators

/-! # Reduction to one repeated object by naturality -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (fullTwist full_pure)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype I] {F : I → C} {X Y Z : C} {i d n m : ℕ}


open Boundary
namespace Slots
variable {J : Type*} {D E : J → C} (t : BraidingTwist C) (Y : C)

def post (f : X ⟶ Z) : (𝟙_ C ⟶ X) →ₗ[ℂ] (𝟙_ C ⟶ Z) where
  toFun v := v ≫ f
  map_add' _ _ := Preadditive.add_comp ..
  map_smul' _ _ := Linear.smul_comp ..

omit [BraidedCategory C] in
theorem column_bijective (f : X ⟶ X) [IsIso f] : Function.Bijective (column f).dualMap := by
  let e := Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (asIso f)
  have eq : (column f).dualMap = e.dualMap.toLinearMap := by
    ext v x
    change v (x ≫ f) = v (e x)
    simp [e,Linear.homCongr_apply]
  rw [eq]
  exact e.dualMap.bijective

theorem bijective {l : List J} {f} (hf : f ∈ family D t l Y) : Function.Bijective f := by
  obtain ⟨g,hg,rfl⟩ := hf
  cases hg
  exact column_bijective _

variable (q : ∀ j, E j ⟶ D j)

theorem transport (u v z : List J)
    (x : Module.Dual ℂ (𝟙_ C ⟶ obj D (u ++ (v ++ z)) ⊗ Y)) :
    (post (tensorMap q (u ++ (v ++ z)) ▷ Y)).dualMap ((column (turn D t u v z ▷ Y)).dualMap x) =
    (column (turn E t u v z ▷ Y)).dualMap ((post (tensorMap q (u ++ (v ++ z)) ▷ Y)).dualMap x) := by
  ext y
  change x ((y ≫ tensorMap q _ ▷ Y) ≫ turn D t u v z ▷ Y) =
    x ((y ≫ turn E t u v z ▷ Y) ≫ tensorMap q _ ▷ Y)
  rw [Category.assoc,Category.assoc,← comp_whiskerRight,← comp_whiskerRight,natural_turn]

theorem retract (l : List J) (p : ∀ j, D j ⟶ E j) (h : ∀ j ∈ l, p j ≫ q j = 𝟙 _)
    (ss : SplitFamily (family E t l Y)) : SplitFamily (family D t l Y) := by
  refine ss.subspace (post (tensorMap q l ▷ Y)).dualMap ?_ ?_ ?_
    (fun _ hf => (bijective t Y hf).surjective) (fun _ hf => (bijective t Y hf).injective)
  · intro x y eq
    ext v
    have he := DFunLike.congr_fun eq (v ≫ tensorMap p l ▷ Y)
    change x ((v ≫ tensorMap p l ▷ Y) ≫ tensorMap q l ▷ Y) =
      y ((v ≫ tensorMap p l ▷ Y) ≫ tensorMap q l ▷ Y) at he
    rwa [Category.assoc,← comp_whiskerRight,tensorMap_retract _ _ _ h,id_whiskerRight,
      Category.comp_id] at he
  · rintro _ ⟨g,hg,rfl⟩
    cases hg with
    | interval u v z => exact ⟨_,⟨_,.interval u v z,rfl⟩,transport t Y q u v z⟩
  · rintro _ ⟨g,hg,rfl⟩
    cases hg with
    | interval u v z => exact ⟨_,⟨_,.interval u v z,rfl⟩,transport t Y q u v z⟩

theorem of_constant (l : List J) (ss : ∀ X : C, SplitFamily (family (fun _ : J => X) t l Y)) :
    SplitFamily (family D t l Y) := by
  let B : Fin l.length → C := D ∘ l.get
  have aux (j : J) : ∃ (p : D j ⟶ ⨁ B) (q : ⨁ B ⟶ D j), j ∈ l → p ≫ q = 𝟙 _ := by
    by_cases h : j ∈ l
    · obtain ⟨i,rfl⟩ := List.get_of_mem h
      exact ⟨biproduct.ι B i,biproduct.π B i,fun _ => biproduct.ι_π_self B i⟩
    exact ⟨0,0,fun hj => (h hj).elim⟩
  choose p q h using aux
  exact retract t Y (E := fun _ => ⨁ B) q l p h (ss _)

/-- It suffices to use the same object in every moving slot. -/
def Repeated (C : Type*) [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
    (t : BraidingTwist C) (J : Type*) : Prop :=
  ∀ (X Y : C) (l : List J), SplitFamily (family (fun _ => X) t l Y)

omit [Fintype I] in
theorem repeated_splitting (F : I → C) (h : Repeated C t (Packet I)) : TurnSplitting F t := by
  intro l Z
  exact of_constant t Z l (fun X => h X Z l)

end Slots
end CatLib.Frobenius.Disk
