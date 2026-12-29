/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:30:37 +08:00
-/
module

public import CatLib.Models.RankFour.AdjointE8.Induction
public import CatLib.Models.RankFour.Membership
public import CatLib.FusionCategory.Grothendieck.Restriction
public import CatLib.FusionCategory.Grading.AdjointSquares
public import CatLib.FusionCategory.Grothendieck.TableRealization

/-! # The adjoint E₈ row as a fusion category

Take the even vertices among all right modules of the level-28 E₈
algebra. They form a full fusion subcategory under relative tensor
product. Its four simple objects have exactly the catalogue table.
-/

@[expose] public section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory FusionTable
open scoped Classical
attribute [local instance] comm moduleFusion moduleRigid modulePreadditive Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 950000

noncomputable local instance : Fintype (SimpleClass Modules) := Fintype.ofEquiv _ numbering

theorem product_vertex (i j l : Fin 4) :
    categoryTable ℂ numbering (vertex i) (vertex j) (vertex l) = Model.adjointE8.table i j l :=
  Int.ofNat_inj.mp ((even_products i j (vertex l)).trans (expanded_vertex i j l))

theorem dual_vertex (i : Fin 4) :
    fusionDualClass ℂ (numbering (vertex i)) = numbering (vertex i) := by
  have h := fusionMultiplicity_unit ℂ (numbering (vertex i)) (numbering (vertex i))
  rw [← numbering_zero] at h
  change (categoryTable ℂ numbering (vertex i) (vertex i) (vertex 0) : ℤ) = _ at h
  rw [product_vertex,(by decide : ∀ i, Model.adjointE8.table i i 0 = 1) i] at h
  split at h
  · exact Eq.symm ‹_›
  · norm_num at h

/-- The columns numbered 0, 6, 4, 2 are closed under relative tensor
products. In particular, no odd module occurs as a summand. -/
noncomputable def even : ClosedSimpleClasses ℂ Modules where
  mem a := ∃ i, numbering (vertex i) = a
  unit := ⟨0,numbering_zero⟩
  dual := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i,(dual_vertex i).symm⟩
  mul := by
    rintro _ _ t ⟨i,rfl⟩ ⟨j,rfl⟩ h
    obtain ⟨l,rfl⟩ := numbering.surjective t
    obtain ⟨r,hr⟩ := vertex_of_expanded (l := l) (i := i) (j := j)
      (by rw [← even_products]; exact Int.ofNat_ne_zero.mpr h)
    exact ⟨r,congrArg numbering hr⟩

theorem even_indices (a : Fin 8) :
    even.mem (numbering a) ↔ a ∈ Finset.univ.map vertex := by
  simp [even]

theorem product_parity {i j l : Fin 8} (h : categoryTable ℂ numbering i j l ≠ 0) :
    (i.val + j.val) % 2 = l.val % 2 :=
  parity_of_induction l (fun a b => categoryTable ℂ numbering a b l)
    (fun x y => free_products x y l) h

/-- Every product of a simple with its dual is even, and the square
of vertex four alone contains all four even vertices. -/
theorem adjoint_property :
    even.property = adjointSubcategory (⊤ : ObjectProperty Modules) := by
  apply even.adjoint_of_squares
  intro l
  constructor
  · rintro ⟨r,rfl⟩
    refine ⟨numbering (vertex 2),?_⟩
    rw [dual_vertex]
    change categoryTable ℂ numbering (vertex 2) (vertex 2) (vertex r) ≠ 0
    rw [product_vertex]
    exact (by decide : ∀ r, Model.adjointE8.table 2 2 r ≠ 0) r
  · rintro ⟨t,h⟩
    obtain ⟨a,rfl⟩ := numbering.surjective t
    obtain ⟨b,hb⟩ := numbering.surjective (fusionDualClass ℂ (numbering a))
    obtain ⟨c,rfl⟩ := numbering.surjective l
    rw [← hb] at h
    have vac : categoryTable ℂ numbering b a 0 ≠ 0 := by
      have v := fusionMultiplicity_unit ℂ (numbering b) (numbering a)
      rw [← numbering_zero,ite_eq_left hb] at v
      exact Int.ofNat_ne_zero.mp (v.trans_ne one_ne_zero)
    have x := product_parity vac
    have y := product_parity (i := a) (j := b) (l := c) h
    have z : c.val % 2 = 0 := by omega
    obtain ⟨r,hr⟩ := (by decide : ∀ c : Fin 8, c.val % 2 = 0 → ∃ r, vertex r = c) c z
    exact ⟨r,congrArg numbering hr⟩

/-- The tensor category of modules on the even part of the E₈ graph. -/
abbrev Category := even.Category

noncomputable instance fusion : FusionCategory ℂ Category := even.fusionCategory

noncomputable def labels : Fin 4 ≃ SimpleClass Category :=
  even.restrictedLabels numbering vertex even_indices

theorem table : categoryTable ℂ labels = Model.adjointE8.table := by
  rw [labels,ClosedSimpleClasses.categoryTable_restrictedLabels]
  exact funext₃ product_vertex

noncomputable def realization : Realization.{1,0} ℂ Model.adjointE8.table_laws :=
  .ofTable ℂ _ Category labels table

theorem represents : Model.adjointE8.Represents Category :=
  ⟨realization.identification⟩

theorem rank : Nat.card (SimpleClass Category) = 4 :=
  (Nat.card_congr labels.symm).trans (Nat.card_fin _)

end CatLib.RankFour.AdjointE8
