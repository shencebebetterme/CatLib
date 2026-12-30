/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:33:20 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.TwoCore
public import CatLib.TwoCategory.EquivalenceLift

/-! # Comparing presentations over a fixed object

For a pseudofunctor inducing equivalences on hom categories, two lifts
of the same object are equivalent over that object. Once both comparison
triangles are given, the comparison of their forward arrows is unique.
For the uniqueness assertion only local full faithfulness is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {A B : Type*} [Bicategory A] [Bicategory B] (F : A ⥤ᵖ B)
  {a b : A} {w : B} {x : F.obj a ⟶ w} {y : F.obj b ⟶ w}

/-- Compare two presentations by an equivalence equipped with an
invertible 2-cell filling the triangle over the given target. -/
theorem exists_equivalence_over (he : ∀ i j, (F.mapFunctor i j).IsEquivalence)
    (hx : Bicategory.IsEquivalence x) (hy : Bicategory.IsEquivalence y) :
    ∃ E : Bicategory.Equivalence a b, Nonempty (F.map E.hom ≫ y ≅ x) := by
  obtain ⟨f,⟨u⟩,⟨v⟩⟩ := hx
  obtain ⟨g,⟨r⟩,⟨s⟩⟩ := hy
  let e : Bicategory.Equivalence (F.obj a) w := .mkOfAdjointifyCounit u v
  let d : Bicategory.Equivalence (F.obj b) w := .mkOfAdjointifyCounit r s
  obtain ⟨E,⟨t⟩,_⟩ := exists_equivalence_of_map F he (chain e (reverse d))
  exact ⟨E,⟨whiskerRightIso t y ≪≫ α_ x g y ≪≫ whiskerLeftIso x s ≪≫ ρ_ x⟩⟩

/-- There is a unique invertible 2-cell carrying one triangle to the
other. It is determined by postcomposing with the second presentation. -/
theorem existsUnique_iso_over [(F.mapFunctor a b).Full] [(F.mapFunctor a b).Faithful]
    (hy : Bicategory.IsEquivalence y) {f g : a ⟶ b}
    (i : F.map f ≫ y ≅ x) (j : F.map g ≫ y ≅ x) :
    ∃! t : f ≅ g, F.map₂ t.hom ▷ y ≫ j.hom = i.hom := by
  let := hy.postcomp (F.obj a)
  let K := F.mapFunctor a b ⋙ postcomp (F.obj a) y
  let e : K.obj f ≅ K.obj g := i ≪≫ j.symm
  have test (t : f ≅ g) :
      F.map₂ t.hom ▷ y ≫ j.hom = i.hom ↔ K.map t.hom = e.hom := by
    change K.map t.hom ≫ j.hom = i.hom ↔ K.map t.hom = i.hom ≫ j.inv
    rw [Iso.eq_comp_inv]
  refine ⟨K.preimageIso e,(test _).mpr (K.map_preimage e.hom),?_⟩
  intro t h
  exact Iso.ext (K.map_injective (((test t).mp h).trans (K.map_preimage e.hom).symm))

end CatLib.TwoCategory
