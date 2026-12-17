/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:36:14 +08:00
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Functor
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-! # Reassembling a category from its fibers over a groupoid -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {B : Type u₂} [Groupoid.{v₂} B]

/-- A family of groupoids with functorial relabeling over a groupoid has a
groupoid as its total category. An arrow is inverted in the base and the fiber. -/
@[instance_reducible] def groupoidOfLabeledFibers (F : B ⥤ Grpd) : Groupoid (Grothendieck (F ⋙ Grpd.forgetToCat)) :=
  Groupoid.ofIsIso fun {X Y} f => by
    let P := F ⋙ Grpd.forgetToCat
    have : IsIso f.fiber := @IsIso.of_groupoid (F.obj Y.base) _ _ _ f.fiber
    exact (Grothendieck.isoMk (F := P) (asIso f.base) (asIso f.fiber)).isIso_hom

/-- Give an object its own base label and the identity identification with it. -/
def identityLabel (p : C ⥤ B) : C ⥤ Comma p (𝟭 B) where
  obj X := ⟨X, p.obj X, 𝟙 _⟩
  map f := ⟨f, p.map f, by simp⟩

/-- Forgetting a chosen identification of the boundary with another label is
an equivalence because every relabeling is invertible. -/
def forgetLabelEquivalence (p : C ⥤ B) : Comma p (𝟭 B) ≌ C where
  functor := Comma.fst _ _
  inverse := identityLabel p
  unitIso := NatIso.ofComponents (fun X => Comma.isoMk (Iso.refl _) (asIso X.hom).symm (by simp [identityLabel]))
    (fun {X Y} f => by
      ext
      · simp [identityLabel]
      · apply (cancel_mono Y.hom).mp
        simp [identityLabel, Category.assoc])
  counitIso := Iso.refl _
  functor_unitIso_comp X := by change 𝟙 X.left ≫ 𝟙 X.left = _; simp

/-- For any boundary functor `p` over a groupoid, the total category of labeled
fibers recovers the original category, on both objects and arrows. The fiber at
`b` has objects `(X, p X ≅ b)` and arrows preserving that identification. -/
def labeledFiberEquivalence (p : C ⥤ B) : Grothendieck (CostructuredArrow.functor p) ≌ C :=
  (CostructuredArrow.grothendieckPrecompFunctorEquivalence p (𝟭 B)).trans (forgetLabelEquivalence p)

end CatLib
