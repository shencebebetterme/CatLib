/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:29:58 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.BosonIntegral

/-! # The modular object of a Radford–Majid bosonization

No extra adjoint of the center forgetful functor is needed. Its
underlying integral is still an integral by rigidity and length.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf.Bosonization
open CategoryTheory MonoidalCategory MonoidalOpposite Category
open Augmented RightModules Radford
open scoped MonObj ComonObj HopfObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
attribute [local instance 2000] RightRigidCategory.rightDual
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {B : Center C} [HopfObj B] {I : Center C}
    (d : Integral (leftData B).augmentation (mop I)) {χ : Character B} (w : d.Character χ)

include w in
theorem formula_of_left :
    letI := FiniteMultitensorCategory.reverseTensor k C
    letI := (data B).modules k
    Nonempty (modular k (RightModules (mop (carrier B))) ≅
      (restrictCharacter _ (forgetCharacter χ)).obj (mop ((I.1ᘁ : C) ⊗ modular k C))) := by
  let := FiniteMultitensorCategory.reverseTensor k C
  obtain ⟨i⟩ := reversed_object k ((isTensorInvertible_mop_iff I.1).mp
    ((data B).integral_invertible k (underlying k d)))
  obtain ⟨j⟩ := (data B).formula_of_character k (underlying k d) (underlying_character k d w)
  exact ⟨j ≪≫ (restrictCharacter _ (forgetCharacter χ)).mapIso i⟩

include w in
theorem unimodular_of_left :
    letI := FiniteMultitensorCategory.reverseTensor k C
    letI := (data B).modules k
    Nonempty (modular k (RightModules (mop (carrier B))) ≅ 𝟙_ (RightModules (mop (carrier B)))) ↔
      Nonempty (I.1 ≅ modular k C) ∧ χ = (leftData B).augmentation := by
  obtain ⟨i⟩ := modular_reverse k C
  let := FiniteMultitensorCategory.reverseTensor k C
  rw [(data B).unimodular k (underlying k d) (underlying_character k d w),forget_iff]
  exact and_congr ⟨fun ⟨j⟩ => ⟨j.unmop ≪≫ i⟩,fun ⟨j⟩ => ⟨(j ≪≫ i.symm).mop⟩⟩ Iff.rfl

variable (B) in
/-- Theorem 6.1 and Corollary 6.2, starting with just B in the center.
The right integral is in the center. Its left character is χ ∘ S. -/
theorem formula :
    letI := FiniteMultitensorCategory.reverseTensor k C
    letI := (data B).modules k
    ∃ (J : Center C) (a : Integral (braided B).augmentation J)
      (b : Mon.mk B ⟶ Mon.trivial (Center C)),
      IsTensorInvertible J ∧ a.Character b ∧
      Nonempty (modular k (RightModules (mop (carrier B))) ≅
        (restrictCharacter _ (forgetCharacter (leftFunction b))).obj
          (mop ((J.1ᘁ : C) ⊗ modular k C))) ∧
      (Nonempty (modular k (RightModules (mop (carrier B))) ≅
          𝟙_ (RightModules (mop (carrier B)))) ↔
        Nonempty (J.1 ≅ modular k C) ∧ leftFunction b = (leftData B).augmentation) := by
  let := CentralEnd.finiteMultitensor k C
  let := antipode_iso k B
  obtain ⟨J,a,b,h,w,_⟩ := (braided B).formula k
  exact ⟨J,a,b,h,w,formula_of_left k (leftIntegral a) (left_character a w),
    unimodular_of_left k (leftIntegral a) (left_character a w)⟩

end CatLib.CentralHopf.Bosonization
