/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:50:42 +08:00
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Finite sums of distinguished triangles

A triangle receiving maps from distinguished triangles is distinguished
when each of the three vertices is the corresponding finite coproduct.
We use the universal property inside the category of triangles and
identify the finite coproduct with Mathlib's product triangle.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Category Limits Pretriangulated
set_option backward.isDefEq.respectTransparency false

variable {J C : Type*} [Category* C] [HasShift C ℤ]
  {S : J → Triangle C} {T : Triangle C} (i : ∀ j, S j ⟶ T)
  (h₁ : IsColimit (Cofan.mk T.obj₁ (f := fun j => (S j).obj₁) (fun j => (i j).hom₁)))
  (h₂ : IsColimit (Cofan.mk T.obj₂ (f := fun j => (S j).obj₂) (fun j => (i j).hom₂)))
  (h₃ : IsColimit (Cofan.mk T.obj₃ (f := fun j => (S j).obj₃) (fun j => (i j).hom₃)))

/-- If all three cocones of vertices are coproducts, the maps of
triangles exhibit a coproduct in `Triangle C`. -/
def triangleCoproduct : IsColimit (Cofan.mk T i) := by
  refine Cofan.IsColimit.mk _
    (fun s => Triangle.homMk _ _
      (Cofan.IsColimit.desc h₁ (fun j => (s.inj j).hom₁))
      (Cofan.IsColimit.desc h₂ (fun j => (s.inj j).hom₂))
      (Cofan.IsColimit.desc h₃ (fun j => (s.inj j).hom₃)) ?_ ?_ ?_) ?_ ?_
  · apply Cofan.IsColimit.hom_ext h₁
    intro j
    dsimp
    erw [← (i j).comm₁_assoc,
      Cofan.IsColimit.fac h₂ (fun j => (s.inj j).hom₂) j,
      Cofan.IsColimit.fac_assoc h₁ (fun j => (s.inj j).hom₁) j, (s.inj j).comm₁]
  · apply Cofan.IsColimit.hom_ext h₂
    intro j
    dsimp
    erw [← (i j).comm₂_assoc,
      Cofan.IsColimit.fac h₃ (fun j => (s.inj j).hom₃) j,
      Cofan.IsColimit.fac_assoc h₂ (fun j => (s.inj j).hom₂) j, (s.inj j).comm₂]
  · apply Cofan.IsColimit.hom_ext h₃
    intro j
    dsimp
    erw [← (i j).comm₃_assoc, ← Functor.map_comp,
      Cofan.IsColimit.fac h₁ (fun j => (s.inj j).hom₁) j,
      Cofan.IsColimit.fac_assoc h₃ (fun j => (s.inj j).hom₃) j, (s.inj j).comm₃]
  · intro s j
    exact Triangle.hom_ext _ _ (Cofan.IsColimit.fac h₁ (fun j => (s.inj j).hom₁) j) (Cofan.IsColimit.fac h₂ (fun j => (s.inj j).hom₂) j)
      (Cofan.IsColimit.fac h₃ (fun j => (s.inj j).hom₃) j)
  · intro s m hm
    apply Triangle.hom_ext
    · apply Cofan.IsColimit.hom_ext h₁
      intro j
      exact (congrArg TriangleMorphism.hom₁ (hm j)).trans (Cofan.IsColimit.fac h₁ (fun j => (s.inj j).hom₁) j).symm
    · apply Cofan.IsColimit.hom_ext h₂
      intro j
      exact (congrArg TriangleMorphism.hom₂ (hm j)).trans (Cofan.IsColimit.fac h₂ (fun j => (s.inj j).hom₂) j).symm
    · apply Cofan.IsColimit.hom_ext h₃
      intro j
      exact (congrArg TriangleMorphism.hom₃ (hm j)).trans (Cofan.IsColimit.fac h₃ (fun j => (s.inj j).hom₃) j).symm

include h₁ h₂ h₃ in
/-- A finite sum of distinguished triangles with arbitrary coproduct
presentations of the vertices is distinguished. -/
theorem distinguished_of_coproduct [Finite J] [Preadditive C] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (h : ∀ j, S j ∈ distTriang C) : T ∈ distTriang C := by
  have : HasProduct S := ⟨⟨_, productTriangle.isLimitFan S⟩⟩
  have : HasBiproduct S := HasBiproduct.of_hasProduct S
  let e : T ≅ productTriangle S :=
    (triangleCoproduct i h₁ h₂ h₃).coconePointUniqueUpToIso (biproduct.isColimit S) ≪≫
      (biproduct.isLimit S).conePointUniqueUpToIso (productTriangle.isLimitFan S)
  exact isomorphic_distinguished _ (productTriangle_distinguished S h) _ e

end CatLib
