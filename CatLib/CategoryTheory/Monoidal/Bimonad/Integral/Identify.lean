/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:13:01 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Integral.Scalar
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Identifying both value functors by the adjunction -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Integral
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T)
variable {X Y : C}

variable {J K : C ⥤ C}

theorem mateR_iso {f : X ⟶ Y} [IsIso f] : IsIso (fᘁ) :=
  ((R C).mapIso (asIso f)).unop.isIso_hom

theorem mateL_iso {f : X ⟶ Y} [IsIso f] : IsIso (ᘁf) :=
  ((L C).mapIso (asIso f)).unop.isIso_hom

instance dualCounit_iso (e : prefixDual K ⋙ J ⟶ 𝟭 C) [IsIso e] :
    IsIso (dualCounit e) := by
  have (X : C) : IsIso ((dualCounit e).app X) := by
    have : IsIso ((K.map (rl X).inv)ᘁ) := mateR_iso
    have : IsIso (capR e X) := by unfold capR; infer_instance
    have : IsIso (ᘁ(capR e X)) := mateL_iso
    change IsIso ((rl X).hom ≫ ᘁ(capR e X))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

def postfixIso {I : C ⥤ C} (i : J ≅ I) : postfixDual I ≅ postfixDual J :=
  Functor.isoWhiskerLeft (R C) (Functor.isoWhiskerRight (NatIso.op i) (L C).leftOp)

def prefixIso {H : C ⥤ C} (i : K ≅ H) : prefixDual H ≅ prefixDual K :=
  Functor.isoWhiskerLeft (L C) (Functor.isoWhiskerRight (NatIso.op i) (R C).leftOp)

def identifyValue (E : C ≌ C) (F : C ⥤ C) (i : 𝟭 C ≅ F ⋙ E.inverse) :
    E.functor ≅ F :=
  Functor.isoWhiskerRight i E.functor ≪≫ Functor.isoWhiskerLeft F E.counitIso ≪≫
    F.rightUnitor

variable (I H : C ≌ C) (A : J ⊣ prefixDual K)

include A in
def identifyRight (p : H.inverse ≅ postfixDual I.functor) (i : I.functor ≅ J) :
    H.functor ≅ K := by
  have := Functor.isEquivalence_of_iso i
  have := A.isEquivalence_right_of_isEquivalence_left
  exact identifyValue H K (asIso (dualCounit A.counit) ≪≫
    Functor.isoWhiskerLeft K (postfixIso i ≪≫ p.symm))

include A in
def identifyLeft (p : I.inverse ≅ prefixDual H.functor) (i : H.functor ≅ K) :
    I.functor ≅ J := by
  let w := prefixIso i ≪≫ p.symm
  have := Functor.isEquivalence_of_iso w.symm
  have := A.isEquivalence_left_of_isEquivalence_right
  exact identifyValue I J (asIso A.unit ≪≫ Functor.isoWhiskerLeft J w)

end CatLib.Bimonad.Integral
