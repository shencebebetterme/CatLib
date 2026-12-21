/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:58:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.HopfEquivalence

/-! # Braiding-compatible augmentations -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Functor.OplaxMonoidal BraidedCategory
variable [BraidedCategory C]

namespace Augmentation
variable {T : Monad C} [IsBimonad T] (a : Augmentation T)

/-- The equation in Corollary 5.9 with both unitors displayed. -/
def Compatible : Prop := ∀ X,
  T.map (ρ_ X).inv ≫ δ T.toFunctor X (𝟙_ C) ≫ a.e.app X ▷ T.obj (𝟙_ C) =
    T.map (λ_ X).inv ≫ δ T.toFunctor (𝟙_ C) X ≫ (β_ (T.obj (𝟙_ C)) (T.obj X)).hom ≫
      a.e.app X ▷ T.obj (𝟙_ C)

theorem compatible_iff : a.Compatible ↔
    ∀ X, (a.v X).f = (a.u X).f ≫ (β_ (T.obj (𝟙_ C)) X).hom := by
  unfold Compatible
  apply forall_congr'
  intro X
  change _ ↔ _ = (T.map (λ_ X).inv ≫ δ T.toFunctor (𝟙_ C) X ≫
    T.obj (𝟙_ C) ◁ a.e.app X) ≫ _
  erw [assoc,assoc,braiding_naturality_right]
  try rfl

end Augmentation

namespace Augmented
variable {A B : Augmented C}

theorem compatible_of_iso (e : A ≅ B) (h : B.a.Compatible) : A.a.Compatible := by
  let i : A.T ≅ B.T :=
    ⟨e.hom.f,e.inv.f,congrArg Hom.f e.hom_inv_id,congrArg Hom.f e.inv_hom_id⟩
  have : IsIso (e.hom.f.app (𝟙_ C)) :=
    inferInstanceAs (IsIso (((monadToFunctor C).mapIso i).hom.app _))
  rw [Augmentation.compatible_iff] at *
  intro X
  rw [← cancel_mono (X ◁ e.hom.f.app (𝟙_ C)),← e.hom.v,h,e.hom.u_assoc,
    braiding_naturality_left,assoc]

theorem compatible_central (A : Augmented C) (p : regular C A) :
    A.a.Compatible ↔ ∀ X, (A.central p).data.s X = (β_ (A.central p).X X).hom := by
  rw [Augmentation.compatible_iff]
  apply forall_congr'
  intro X
  let j := A.T.forget.mapIso ((A.reg p).comparison X)
  change (A.a.v X).f = j.hom ≫ (β_ _ _).hom ↔ j.inv ≫ (A.a.v X).f = (β_ _ _).hom
  exact (Iso.inv_comp_eq j).symm

end Augmented

namespace CentralBialg
variable (B : CentralBialg C)
def Standard : Prop := ∀ X, B.data.s X = (β_ B.X X).hom

theorem compatible (h : B.Standard) : B.realize.a.Compatible := by
  rw [Augmentation.compatible_iff]
  intro X
  let := B.data.bimonad
  change (B.data.augmentation.v X).f = (B.data.augmentation.u X).f ≫ (β_ (B.X ⊗ 𝟙_ C) X).hom
  rw [B.data.v_f,B.data.u_f,braiding_naturality_left,h X]

/-- With the ambient braiding the reconstructed algebra is a Hopf object in C. -/
@[instance_reducible] def standardHopf (b : B.Standard) {S : B.X ⟶ B.X}
    (h : B.data.Antipode S) : HopfObj B.X where
  mul_comul := by
    have t := B.data.mul_comul
    rw [b B.X] at t
    exact t
  one_comul := B.data.one_comul
  mul_counit := B.data.mul_counit
  one_counit := B.data.one_counit
  antipode := S
  antipode_left := h.left
  antipode_right := h.right

end CentralBialg
end CatLib.Bimonad
