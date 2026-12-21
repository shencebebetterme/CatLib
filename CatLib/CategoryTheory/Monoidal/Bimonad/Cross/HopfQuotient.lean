/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:18:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.HopfMate
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Cancellation
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadInverse

/-! # The Hopf property of a cross quotient -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] {T P : Monad C} [IsBimonad T] [IsBimonad P]
    {f : T ⟶ P} (t : IsBimonadHom f)
local notation "R" => Monad.algebraFunctorOfMonadHom f

def forgetTriangle (f : T ⟶ P) :
    Monad.algebraFunctorOfMonadHom f ⋙ T.forget ≅ 𝟭 P.Algebra ⋙ P.forget := Iso.refl _

theorem triangle_monoidal :
    letI := restrictMonoidal t
    (forgetTriangle f).hom.IsMonoidal := by
  let := restrictMonoidal t
  constructor
  · change (𝟙 (𝟙_ C) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  · intro X Y
    change (𝟙 (X.A ⊗ Y.A) ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 X.A ⊗ₘ 𝟙 Y.A) ≫ 𝟙 _ ≫ 𝟙 _
    simp

variable [HasReflexiveCoequalizers C] (pt : PreservesReflexive T.toFunctor)
    (pp : PreservesReflexive P.toFunctor)
    {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f)
include pt pp

/-- Proposition 4.13, assuming preservation in the left variable only. -/
theorem left_quotient (l : LeftFusionInvertible T) (k : LeftFusionInvertible P)
    (r : ∀ X : C, PreservesReflexive (tensorRight X)) :
    letI := quotientBimonad a t
    LeftFusionInvertible a.toMonad := by
  let := restrictMonoidal t
  let := a.leftAdjointOplaxMonoidal
  have := triangle_monoidal t
  have h := transfer_left (T.adj.comp a) P.adj (𝟭 P.Algebra) (forgetTriangle f)
    (fun X => (Adjunction.left_iff P X).mp (k X))
  exact fun X => Adjunction.left_at a X (cancel_left a l h
    (tensorRight_preserves pt r) (tensorRight_preserves pp r) X)

/-- Proposition 4.13, assuming preservation in the right variable only. -/
theorem right_quotient (l : RightFusionInvertible T) (k : RightFusionInvertible P)
    (r : ∀ X : C, PreservesReflexive (tensorLeft X)) :
    letI := quotientBimonad a t
    RightFusionInvertible a.toMonad := by
  let := restrictMonoidal t
  let := a.leftAdjointOplaxMonoidal
  have := triangle_monoidal t
  have h := transfer_right (T.adj.comp a) P.adj (𝟭 P.Algebra) (forgetTriangle f)
    (fun M X => (Adjunction.right_iff P X).mp (fun Y => k Y X) M)
  exact fun X Y => Adjunction.right_at a Y (fun M => cancel_right a l h
    (tensorLeft_preserves pt r) (tensorLeft_preserves pp r) M Y) X

theorem hopf_quotient (l : LeftFusionInvertible T) (k : LeftFusionInvertible P)
    (l' : RightFusionInvertible T) (k' : RightFusionInvertible P)
    (r : ∀ X : C, PreservesReflexive (tensorRight X))
    (s : ∀ X : C, PreservesReflexive (tensorLeft X)) :
    ∃ h : HasPairs f, letI : IsBimonad (quotient T f h) := quotientBimonad (adj f h) t
      LeftFusionInvertible (quotient T f h) ∧ RightFusionInvertible (quotient T f h) := by
  let h := hasPairs f pp
  exact ⟨h,left_quotient t pt pp (adj f h) l k r,right_quotient t pt pp (adj f h) l' k' s⟩

end CatLib.Bimonad.Cross
