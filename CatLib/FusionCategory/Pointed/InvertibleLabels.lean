/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:06:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses

/-! # Counting invertible classes in a fusion category

The invertible simples of the ambient category label the pointed part
and give all units of the skeleton. This also computes its dimension
and recovers the number of units directly from a marked table.

The equivalence and dimension formulas are extracted from Ce Shen's
Tambara–Yamagami dimension and unit calculations in CatLib.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)]
local notation "U" => (Skeleton C)ˣ

/-- The dimension of a subcategory supported on invertibles is its rank. -/
theorem fpDim_eq_card_of_invertible (S : ClosedSimpleClasses k C)
    (inv : ∀ i, S.mem i → IsTensorInvertible i.rep) :
    S.fpDim = ((Finset.univ.filter S.mem).card : ℝ) := by
  rw [S.fpDim_eq_sum]
  have e : ∀ i ∈ Finset.univ.filter S.mem, fusionFPDim k i.rep ^ 2 = 1 := by
    intro i hi
    rw [fusionFPDim_rep_of_invertible k i (inv i (Finset.mem_filter.mp hi).2), one_pow]
  rw [Finset.sum_congr rfl e]
  simp

/-- Invertible simple labels are exactly the units of the skeleton. -/
def invertibleLabelsEquiv :
    (invertibles k C).Label ≃ (U) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let f (i : (invertibles k C).Label) :=
    ((isTensorInvertible_iff_isUnit i.val.rep).mp i.property).unit
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j e
    have w : toSkeleton i.val.rep = toSkeleton j.val.rep := congrArg Units.val e
    exact Subtype.ext (SimpleClass.eq_of_nonempty_rep_iso (toSkeleton_eq_toSkeleton_iff.mp w))
  intro u
  let X := (fromSkeleton C).obj u.val
  have hx : toSkeleton X = u := toSkeleton_fromSkeleton_obj _
  have inv := (isTensorInvertible_iff_isUnit X).mpr (hx ▸ u.isUnit)
  let := inv.simple
  refine ⟨⟨.of X,inv.of_iso (SimpleClass.repOfIso X).symm⟩,?_⟩
  exact Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso X⟩).trans hx)

/-- The dimension of the pointed part is the number of invertible classes. -/
theorem fpDim_invertibles :
    (invertibles k C).fpDim = (Nat.card (U) : ℝ) := by
  rw [fpDim_eq_card_of_invertible k _ (fun _ a => a),
    ← Nat.card_congr (invertibleLabelsEquiv k (C := C)),
    Nat.card_eq_fintype_card,Fintype.card_subtype]

omit [Fintype (SimpleClass C)] in
/-- Count the lines using any enumeration with a test for invertibility. -/
theorem card_units_of_marking {I : Type*} [Fintype I] (e : I ≃ SimpleClass C)
    (p : I → Prop) [DecidablePred p] (h : ∀ i, IsTensorInvertible (e i).rep ↔ p i) :
    Nat.card (U) = Fintype.card {i // p i} := by
  let := Fintype.ofEquiv I e
  let u : {i // p i} ≃ (invertibles k C).Label := e.subtypeEquiv (fun i => (h i).symm)
  exact (Nat.card_congr (u.trans (invertibleLabelsEquiv k)).symm).trans
    Nat.card_eq_fintype_card

end CatLib.ClosedSimpleClasses
