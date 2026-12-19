/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:56:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Projection

/-! # Detecting invertible tensorators on reflexive generators -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
universe v
variable {C D E : Type*} [Category* C] [Category.{v} D] [Category.{v} E]
set_option backward.isDefEq.respectTransparency false

/-- Every object has a reflexive presentation by objects in the image of F. -/
def Generated (F : C ⥤ D) : Prop :=
  ∀ Z, ∃ (X Y : C) (f g : F.obj X ⟶ F.obj Y) (p : F.obj Y ⟶ Z), ReflexiveQuotient f g p

variable [MonoidalCategory D] [MonoidalCategory E]
  [Polyad.TensorExact D] [Polyad.TensorExact E]
  {F : C ⥤ D} (G : D ⥤ E) [G.LaxMonoidal] [Monad.PreservesColimitOfIsReflexivePair G]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right

theorem tensor_isIso (gen : Generated F) (h : ∀ X Y, IsIso (μ G (F.obj X) (F.obj Y)))
    (A B : D) : IsIso (μ G A B) := by
  have k (X : C) (Z : D) : IsIso (μ G (F.obj X) Z) := by
    obtain ⟨U,V,f,g,p,w⟩ := gen Z
    let := h X U
    let := h X V
    exact ((w.map G).map (tensorLeft (G.obj (F.obj X)))).iso
      ((w.map (tensorLeft (F.obj X))).map G)
      (μ G (F.obj X) (F.obj U)) (μ G (F.obj X) (F.obj V)) _
      (μ_natural_right G _ f).symm (μ_natural_right G _ g).symm (μ_natural_right G _ p)
  obtain ⟨U,V,f,g,p,w⟩ := gen A
  let := k U B
  let := k V B
  exact ((w.map G).map (tensorRight (G.obj B))).iso ((w.map (tensorRight B)).map G)
    (μ G (F.obj U) B) (μ G (F.obj V) B) _
    (μ_natural_left G f _).symm (μ_natural_left G g _).symm (μ_natural_left G p _)

end CatLib.MonoidalEM
