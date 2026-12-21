/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:39:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Evaluation

/-! # Full faithfulness of the realization of lax central bialgebras -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace CentralBialg
variable {A B : CentralBialg C} (f : A.realize ⟶ B.realize)
local notation "g" => atUnit f
local notation "I" => 𝟙_ C

instance : IsMonHom (atUnit f) where
  one_hom := by
    have t := f.f.app_η I
    rw [determined f] at t
    change ((λ_ I).inv ≫ η[A.X] ▷ I) ≫ g ▷ I = (λ_ I).inv ≫ η[B.X] ▷ I at t
    rw [assoc,← comp_whiskerRight,cancel_epi,whiskerRight_iff] at t
    exact t
  mul_hom := by
    have t := f.f.app_μ I
    rw [determined f,determined f] at t
    change ((α_ A.X A.X I).inv ≫ μ[A.X] ▷ I) ≫ g ▷ I =
      (A.X ◁ g ▷ I ≫ g ▷ (B.X ⊗ I)) ≫ (α_ B.X B.X I).inv ≫ μ[B.X] ▷ I at t
    rw [assoc,← comp_whiskerRight,multiply (A := A) (B := B),cancel_epi,whiskerRight_iff] at t
    exact t

theorem atUnit_comul (X Y : C) :
    (g ≫ Δ[B.X]) ▷ (X ⊗ Y) ≫ cross B.X (B.data.s X) Y =
      (Δ[A.X] ≫ (g ⊗ₘ g)) ▷ (X ⊗ Y) ≫ cross B.X (B.data.s X) Y := by
  have t := f.tensor X Y
  rw [determined f,determined f,determined f] at t
  change g ▷ (X ⊗ Y) ≫ B.data.split X Y = A.data.split X Y ≫ (g ▷ X ⊗ₘ g ▷ Y) at t
  rw [comp_whiskerRight,comp_whiskerRight,assoc,assoc,cross_left Y g g (atUnit_slide f X)]
  exact t.trans (assoc ..)

instance : IsComonHom (atUnit f) where
  hom_counit := by
    have t := f.augment I
    rw [determined f] at t
    change g ▷ I ≫ ε[B.X] ▷ I ≫ (λ_ I).hom = ε[A.X] ▷ I ≫ (λ_ I).hom at t
    rw [← assoc,← comp_whiskerRight,cancel_mono,whiskerRight_iff] at t
    exact t
  hom_comul := by
    have t := atUnit_comul f I I
    have : IsIso (cross B.X (B.data.s I) I) := by
      rw [B.data.unit,cross]
      infer_instance
    rw [cancel_mono] at t
    apply (whiskerRight_iff _ _).mp
    apply (whiskerRight_iff _ _).mp
    rw [whiskerRight_tensor_symm,whiskerRight_tensor_symm,t]

def recover : A ⟶ B where
  f := atUnit f
  slide := atUnit_slide f

theorem recover_map : realizeMap (recover f) = f := by
  apply Augmented.Hom.ext
  ext X
  exact (determined f X).symm

instance : (realization C).Full where
  map_surjective f := ⟨recover f,recover_map f⟩

end CentralBialg
end CatLib.Bimonad
