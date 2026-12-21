/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:45:04 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Middle

/-! # Hopf operators from equalizers at cofree objects -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Induced
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal]
local notation "H" => F.obj (𝟙_ C)
local notation "d" => l F (𝟙_ C)
local notation "e" => counit a

omit [MonoidalCategory D] in
theorem fork_iso {E A B P Q R : D} {i : E ⟶ A} {f g : A ⟶ B} {w : i ≫ f = i ≫ g}
    (L : IsLimit (Fork.ofι _ w)) (m : A ⟶ P) [IsIso m] (n : B ⟶ Q) [Mono n]
    (u v : P ⟶ Q) (k : E ⟶ R) (s : R ⟶ P) [Mono s] (h : k ≫ s = i ≫ m)
    (a : f ≫ n = m ≫ u) (b : g ≫ n = m ≫ v) (t : s ≫ u = s ≫ v) :
    IsIso k := by
  have : Mono i := mono_of_isLimit_fork L
  have eqn : (s ≫ inv m) ≫ f = (s ≫ inv m) ≫ g := by
    rw [← cancel_mono n,assoc,assoc,assoc,assoc,a,b,IsIso.inv_hom_id_assoc,
      IsIso.inv_hom_id_assoc,t]
  obtain ⟨z,hz⟩ := Fork.IsLimit.lift' L _ eqn
  change z ≫ i = s ≫ inv m at hz
  refine ⟨z,?_,?_⟩
  · rw [← cancel_mono i,assoc,hz,← assoc,h,assoc,IsIso.hom_inv_id,comp_id,id_comp]
  · rw [← cancel_mono s,assoc,h,← assoc,hz,assoc,IsIso.inv_hom_id,comp_id,id_comp]

variable (p : MiddleLimit F)
include p

theorem left_of_middle (X : C) (M : D) [IsIso (u a M)] :
    IsIso (Adjunction.left a X M) := by
  refine fork_iso (p X (U.obj M)).some (F.obj X ◁ u a M) (F.obj X ◁ H ◁ u a M)
    (step F X (H ⊗ M)) (F.obj X ◁ (d ▷ M ≫ (α_ H H M).hom))
    _ _ (left_step a X M) ?_ ?_ (step_assoc X M)
  · rw [step,whisker_exchange_assoc,associator_naturality_right,assoc]
  · rw [← whiskerLeft_comp,lu,whiskerLeft_comp,whiskerLeft_comp]

theorem right_of_middle (M : D) (X : C) [IsIso (v a M)] :
    IsIso (Adjunction.right a M X) := by
  refine fork_iso (p (U.obj M) X).some (v a M ▷ F.obj X)
    ((α_ _ _ _).inv ≫ (v a M ▷ H) ▷ F.obj X)
    ((M ◁ d ≫ (α_ M H H).inv) ▷ F.obj X) (back F (M ⊗ H) X)
    _ _ (right_back a X M) ?_ ?_ (back_assoc X M).symm
  · have c : r F (U.obj M) ≫ v a M ▷ H = v a M ≫ M ◁ d ≫ (α_ M H H).inv := by
      rw [← cancel_mono (α_ M H H).hom,assoc,assoc,assoc,Iso.inv_hom_id,comp_id,rv]
    rw [assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,c,← comp_whiskerRight]
  · rw [back,← associator_inv_naturality_left,whisker_exchange_assoc]

end CatLib.Bimonad.Induced
