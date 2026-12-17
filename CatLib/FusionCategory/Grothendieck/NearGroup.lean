/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:10:30 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionRing.Table.NearGroup
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # The square of the unique noninvertible simple -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open scoped Classical

/-- In a fusion category with a single simple `X` outside a subgroup of simples, the
class of `X²` contains every group label exactly once. The input multiplication
is given by isomorphisms of actual tensor products of simple representatives. -/
theorem category_nearGroup_square (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {n : ℕ} (E : Fin n ≃ SimpleClass C) {G : Type*} [Group G] [Fintype G]
    (e : G ↪ Fin n) (x : Fin n) (hunit : e 1 = E.symm (fusionUnitClass k))
    (hout : ∀ g, e g ≠ x) (hall : ∀ i, i = x ∨ ∃ g, e g = i)
    (hiso : ∀ a b, Nonempty ((E (e a)).rep ⊗ (E (e b)).rep ≅ (E (e (a * b))).rep)) :
    GrothendieckRing.of (E x).rep ^ 2 =
      (∑ g : G, GrothendieckRing.of (E (e g)).rep) +
        (categoryTable k E x x x : ℤ) • GrothendieckRing.of (E x).rep := by
  have hmul (a b : G) (l : Fin n) :
      categoryTable k E (e a) (e b) l = if e (a * b) = l then 1 else 0 := by
    obtain ⟨h⟩ := hiso a b
    refine ((Linear.homCongr k (Iso.refl (E l).rep) h).finrank_eq).trans ?_
    simp [simpleClass_hom_finrank, eq_comm]
  have hs := ((categoryTable_laws k E).nearGroup e x hunit hout hall hmul).2.2.2
  have hnot : x ∉ Finset.univ.map e := by simpa using hout
  have huniv : (Finset.univ : Finset (Fin n)) = insert x (Finset.univ.map e) := by
    ext i
    simpa using hall i
  rw [pow_two, categoryTable_grothendieck_mul k E x x, huniv, Finset.sum_insert hnot, Finset.sum_map, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp [hs, hout]

end CatLib
