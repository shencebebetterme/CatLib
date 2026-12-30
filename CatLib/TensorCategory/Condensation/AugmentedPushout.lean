/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:38:15 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.AugmentedAlgebra
public import CatLib.TensorCategory.Condensation.AugmentedBalance
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Scalar extension along a character is an algebra pushout

For `u : A ⟶ B` and `χ : F(A) ⟶ 𝟙`, the image of the relative algebra
`B_A` under the augmented tensor functor is the pushout of `F(u)` along
`χ` in the category of algebra objects. The target of a test cocone need
not be commutative.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [HasCoequalizers C] [HasCoequalizers D]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (F : C ⥤ D) [F.Braided] [PreservesColimitsOfShape WalkingParallelPair F]
    {A B : C} [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (u : A ⟶ B) [IsMonHom u] (χ : F.mapMon.obj (Mon.mk A) ⟶ Mon.trivial D)
    (tr : ∀ X : C, Centralizes X A) (tr' : ∀ Y : D, Centralizes Y (F.obj A))
    (sep : IsSeparableAlgebraObject A)
local notation "t" => augmentedMonadAction F (Mon.mk A) χ
local notation "L" => LocalModules.fromExtension u

local notation "Q" => descentProjection F u χ tr tr' sep
local notation "R" => descendedAlgebra F u χ tr tr' sep

variable {Z : Mon D} (f : F.mapMon.obj (Mon.mk B) ⟶ Z)
    (h : F.map u ≫ f.hom = χ.hom ≫ MonObj.one (X := Z.X))

/-- The induced algebra map out of the descent, computed on representatives. -/
def descentMap : (R) ⟶ Z := by
  let g : (R).X ⟶ Z.X := coequalizer.desc f.hom
    ((extension_balance_iff F u χ f).mpr h)
  have e : (Q).hom ≫ g = f.hom := by
    rw [descentProjection_hom]
    exact coequalizer.π_desc ..
  exact { hom := g, isMonHom_hom := isMonHom_of_epi (Q).hom g f.hom e }

@[reassoc (attr := simp)] theorem descentProjection_map :
    (Q) ≫ descentMap F u χ tr tr' sep f h = f := by
  apply Mon.Hom.ext
  change (Q).hom ≫ _ = _
  rw [descentProjection_hom]
  exact coequalizer.π_desc ..

/-- The quotient of an algebra extension is the pushout along the character. -/
theorem descent_isPushout :
    IsPushout (F.mapMon.map (Mon.Hom.mk' (M := Mon.mk A) (N := Mon.mk B) u)) χ
      (Q) (default : Mon.trivial D ⟶ (R)) := by
  have w : F.map u ≫ (Q).hom = χ.hom ≫ MonObj.one (X := (R).X) := by
    apply (extension_balance_iff F u χ (Q)).mp
    rw [descentProjection_hom]
    exact (t).balance (L).X.obj
  refine ⟨⟨Mon.Hom.ext w⟩,⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    apply descentMap F u χ tr tr' sep s.inl
    have c := s.condition
    rw [show s.inr = default from Subsingleton.elim _ _] at c
    exact congrArg Mon.Hom.hom c
  · intro s
    exact descentProjection_map F u χ tr tr' sep s.inl _
  · intro s
    exact Subsingleton.elim _ _
  · intro s m hm _
    apply Mon.Hom.ext
    apply (cancel_epi (Q).hom).mp
    exact congrArg Mon.Hom.hom (hm.trans
      (descentProjection_map F u χ tr tr' sep s.inl _).symm)

end CatLib.RightModules
