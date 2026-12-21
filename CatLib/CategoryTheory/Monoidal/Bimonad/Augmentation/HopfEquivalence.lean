/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:57:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.InverseAntipode

/-! # Representability of augmented Hopf monads -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}

namespace Augmented
open Functor.OplaxMonoidal

variable {A B : Augmented C}

theorem Hom.fusion_right (f : A ⟶ B) (X Y : C) :
    rightFusion A.T X Y ≫ (f.f.app X ⊗ₘ f.f.app Y) =
      A.T.map (f.f.app X ▷ Y) ≫ f.f.app (B.T.obj X ⊗ Y) ≫ rightFusion B.T X Y := by
  unfold rightFusion
  rw [assoc,whiskerRight_comp_tensorHom,f.tensor_assoc,← δ_natural_left_assoc,
    whiskerRight_comp_tensorHom_assoc,tensorHom_comp_whiskerRight,f.f.app_μ,assoc]

theorem iso_right (e : A ≅ B) (X Y : C) :
    IsIso (rightFusion A.T X Y) ↔ IsIso (rightFusion B.T X Y) := by
  let i : A.T ≅ B.T :=
    ⟨e.hom.f,e.inv.f,congrArg Hom.f e.hom_inv_id,congrArg Hom.f e.inv_hom_id⟩
  have h (Z : C) : IsIso (e.hom.f.app Z) :=
    inferInstanceAs (IsIso (((monadToFunctor C).mapIso i).hom.app Z))
  rw [← isIso_comp_right_iff _ (e.hom.f.app X ⊗ₘ e.hom.f.app Y),Hom.fusion_right,
    isIso_comp_left_iff,isIso_comp_left_iff]

theorem right_iff_iso (e : A ≅ B) :
    RightFusionInvertible A.T ↔ RightFusionInvertible B.T :=
  forall_congr' fun X => forall_congr' (iso_right e X)

end Augmented

namespace CentralBialg
variable (A : CentralBialg C)

/-- A bialgebra in the center with invertible antipode. -/
def IsHopf : Prop :=
  (∀ X, IsIso (A.data.s X)) ∧ ∃ S : A.X ⟶ A.X, A.data.Antipode S ∧ IsIso S

theorem antipodes : A.LeftHopf ∧ A.RightHopf ↔ A.IsHopf := by
  constructor
  · rintro ⟨⟨S,n,l,t⟩,i,P,p,_⟩
    have h : A.data.Antipode S := ⟨n,l,t⟩
    exact ⟨i,S,h,⟨P,(h.inverse p).2,(h.inverse p).1⟩⟩
  · rintro ⟨i,S,h,m⟩
    exact ⟨⟨S,h.central,h.left,h.right⟩,i,inv S,h.inverse_opposite⟩

/-- Proposition 5.4, including the invertibility of the antipode. -/
theorem criterion :
    (LeftFusionInvertible A.realize.T ∧ RightFusionInvertible A.realize.T ↔
      LeftPreHopf A.realize.T ∧ RightPreHopf A.realize.T) ∧
    (LeftPreHopf A.realize.T ∧ RightPreHopf A.realize.T ↔ A.IsHopf) :=
  ⟨and_congr A.left_criterion.1 A.right_criterion.1,
    (and_congr A.left_criterion.2 A.right_criterion.2).trans A.antipodes⟩

variable (C)

def hopf : ObjectProperty (CentralBialg C) := IsHopf
def augmentedHopf : ObjectProperty (Augmented C) :=
  fun A => LeftFusionInvertible A.T ∧ RightFusionInvertible A.T

/-- Theorem 5.7 and Corollary 5.18(b) of Bruguières, Lack and Virelizier. -/
def hopfEquivalence : (hopf C).FullSubcategory ≌ (augmentedHopf C).FullSubcategory :=
  restrict (hopf C) (augmentedHopf C) (fun B => B.criterion.1.trans B.criterion.2)
    (fun B h => B.a.regular ((show LeftFusionInvertible B.T ∧ RightFusionInvertible B.T from h).1 _))
    (fun e => and_congr (Augmented.left_iff_iso e) (Augmented.right_iff_iso e))

end CentralBialg
end CatLib.Bimonad
