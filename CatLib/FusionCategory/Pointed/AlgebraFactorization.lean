/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:34:57 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.MultiplicityFree
public import CatLib.FusionCategory.Pointed.EtaleEmbedding

/-! # Factoring algebra maps through a fixed subalgebra

An invertible simple occurs with multiplicity at most one in a
connected étale algebra. Thus the factorization of an algebra map
from the pointed subcategory through a given subalgebra depends
only on the support, even when that subalgebra is not pointed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses CondensableAlgebraClass

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem isMonHom_of_comp_mono {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y Z : C} [MonObj X] [MonObj Y] [MonObj Z]
    {j : X ⟶ Z} (i : Y ⟶ Z) [Mono i] [IsMonHom i] [IsMonHom j]
    {f : X ⟶ Y} (h : f ≫ i = j) : IsMonHom f := by
  constructor
  · apply (cancel_mono i).mp
    rw [Category.assoc, h, IsMonHom.one_hom, IsMonHom.one_hom]
  · apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, h, IsMonHom.mul_hom, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, h]

namespace IsConnectedEtaleAlgebraObject
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {Z : C} [MonObj Z]

/-- The entire Hom space from a pointed object lifts whenever some
copy of the object is contained in the subobject. -/
theorem existsUnique_lift_of_pointed (z : IsConnectedEtaleAlgebraObject k Z)
    {X Y : C} (p : pointedSubcategory X) (i : Y ⟶ Z) [Mono i]
    (l : X ⟶ Y) [Mono l] (j : X ⟶ Z) : ∃! f : X ⟶ Y, f ≫ i = j := by
  let := SimpleClass.fintype k C
  rw [← invertibles_property k C] at p
  apply Semisimple.existsUnique_lift_of_finrank_one k
    (IsMultifusionCategory.semisimple (k := k) X) i _ j
  intro a t ht
  have nz : t ≫ l ≠ 0 := fun h => ht ((cancel_mono l).mp (by rw [h, Limits.zero_comp]))
  have nz' : (t ≫ l) ≫ i ≠ 0 := fun h => nz ((cancel_mono i).mp (by rw [h, Limits.zero_comp]))
  let := mono_of_nonzero_from_simple ht
  have inv : IsTensorInvertible a.rep := ((invertibles k C).simple_rep _).mp
    ((invertibles k C).property.prop_of_mono t p)
  exact ⟨⟨_, nz⟩, (z.finrank_invertible_summand inv nz' (ρ_ _)).symm.trans z.2⟩

variable {A B : C} [MonObj A] [MonObj B]

/-- The order test by supports gives a unique commuting triangle for
each pair of maps into the given connected étale algebra. -/
theorem existsUnique_factor_iff_support_le
    (a : IsConnectedEtaleAlgebraObject k A) (b : IsConnectedEtaleAlgebraObject k B)
    (z : IsConnectedEtaleAlgebraObject k Z) (p : pointedSubcategory A)
    (j : A ⟶ Z) (i : B ⟶ Z) [IsMonHom j] [IsMonHom i] :
    (∃! f : A ⟶ B, IsMonHom f ∧ f ≫ i = j) ↔ a.invertibleSupport ≤ b.invertibleSupport := by
  constructor
  · rintro ⟨f, ⟨m, _⟩, _⟩
    exact (a.le_iff_of_pointed b p).mp ((of_le_of_iff a b).mpr ⟨f, m⟩)
  · intro le
    obtain ⟨l, _, hl⟩ := (a.embedding_iff_of_pointed b p).mpr le
    let := b.splitMono i z.not_isZero
    obtain ⟨f, hf, uniq⟩ := z.existsUnique_lift_of_pointed p i l j
    exact ⟨f, ⟨isMonHom_of_comp_mono i hf, hf⟩, fun g h => uniq g h.2⟩

end IsConnectedEtaleAlgebraObject
end CatLib
