/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:47:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.CentralAntipode

/-! # Transport of fusion and the augmented pre-Hopf criterion -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Functor.OplaxMonoidal

namespace Augmented
variable {A B : Augmented C}

theorem Hom.fusion_left (f : A ⟶ B) (X Y : C) :
    leftFusion A.T X Y ≫ (f.f.app X ⊗ₘ f.f.app Y) =
      A.T.map (X ◁ f.f.app Y) ≫ f.f.app (X ⊗ B.T.obj Y) ≫ leftFusion B.T X Y := by
  unfold leftFusion
  rw [assoc,whiskerLeft_comp_tensorHom,f.tensor_assoc,← δ_natural_right_assoc,
    whiskerLeft_comp_tensorHom_assoc,tensorHom_comp_whiskerLeft,f.f.app_μ,assoc]

theorem iso_left (e : A ≅ B) (X Y : C) :
    IsIso (leftFusion A.T X Y) ↔ IsIso (leftFusion B.T X Y) := by
  let i : A.T ≅ B.T :=
    ⟨e.hom.f,e.inv.f,congrArg Hom.f e.hom_inv_id,congrArg Hom.f e.inv_hom_id⟩
  have h (Z : C) : IsIso (e.hom.f.app Z) :=
    inferInstanceAs (IsIso (((monadToFunctor C).mapIso i).hom.app Z))
  rw [← isIso_comp_right_iff _ (e.hom.f.app X ⊗ₘ e.hom.f.app Y),Hom.fusion_left,
    isIso_comp_left_iff,isIso_comp_left_iff]

theorem left_iff_iso (e : A ≅ B) :
    LeftFusionInvertible A.T ↔ LeftFusionInvertible B.T :=
  forall_congr' fun X => forall_congr' (iso_left e X)

theorem pre_iff_iso (e : A ≅ B) :
    LeftPreHopf A.T ↔ LeftPreHopf B.T :=
  forall_congr' (iso_left e (𝟙_ C))

end Augmented

namespace Augmentation
variable {T : Monad C} [IsBimonad T] (a : Augmentation T)

include a in
theorem left_pre_iff : LeftPreHopf T ↔ LeftFusionInvertible T := by
  refine ⟨fun h => ?_,fun h => h _⟩
  let A : Augmented C := ⟨T,a⟩
  have p : Augmented.regular C A := a.regular h
  let e := A.comparison p
  exact (Augmented.left_iff_iso e).mpr
    ((A.central p).left_criterion.1.mpr ((Augmented.pre_iff_iso e).mp h))

def reverse : @Augmentation C _ (tensorReversal C) T (cop T) :=
  @Augmentation.mk C _ (tensorReversal C) T (cop T) a.e a.unit a.mul
    (fun X Y => a.tensor Y X) a.one

include a in
theorem right_pre_iff : RightPreHopf T ↔ RightFusionInvertible T := by
  rw [rightPreHopf_iff]
  exact (@left_pre_iff C _ (tensorReversal C) T (cop T) a.reverse).trans forall_comm

end Augmentation
end CatLib.Bimonad
