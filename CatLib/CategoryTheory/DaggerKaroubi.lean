/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:11:23 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Splitting self-adjoint idempotents

The dagger Karoubi envelope has objects `p² = p = p†`. For arrows satisfying
`q f p = f`, the ambient dagger gives an arrow in the reverse direction.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Idempotents
variable (C : Type*) [Category* C] [DaggerCategory C]

/-- The full subcategory of the Karoubi envelope cut out by `p† = p`. -/
def selfAdjointIdempotents : ObjectProperty (Karoubi C) := fun P => dagger P.p = P.p

/-- Objects of the dagger Karoubi envelope are formal orthogonal summands. -/
abbrev DaggerKaroubi := (selfAdjointIdempotents C).FullSubcategory

instance : DaggerCategory (DaggerKaroubi C) where
  dagger {P Q} f := ObjectProperty.homMk {
    f := dagger f.hom.f
    comm := by
      have w := congrArg dagger f.hom.comm
      simpa only [DaggerCategory.dagger_comp, Category.assoc, show dagger P.obj.p = _ from P.property,
        show dagger Q.obj.p = _ from Q.property] using w }
  dagger_id P := ObjectProperty.hom_ext _ (Karoubi.Hom.ext P.property)
  dagger_comp f g := ObjectProperty.hom_ext _ (Karoubi.Hom.ext (DaggerCategory.dagger_comp _ _))
  dagger_dagger f := ObjectProperty.hom_ext _ (Karoubi.Hom.ext (DaggerCategory.dagger_dagger _))

end CatLib
