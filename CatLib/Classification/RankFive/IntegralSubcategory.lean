/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:18:15 +08:00
-/
module

public import CatLib.Classification.RankFive.ProperSubrings
public import CatLib.Classification.RankFive.CategoricalBounds
public import CatLib.Classification.RankThree.Classification
public import CatLib.Classification.RankThree.Consequences
public import CatLib.Classification.RankTwo.FibonacciRule
public import CatLib.FusionCategory.Grothendieck.SubcategoryTable
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.FusionCategory.Dimension.Subcategory

/-!
# Low-rank fusion subcategories inside a rank-five fusion category

The rank-two and rank-three classification theorems leave only the pointed
tables and the representation table of S₃. This is the categorical reduction
in Lemma 2.3 of [Grothendieck rings of complex fusion categories, rank 5](https://hexagonmath.org/pdf/2611.00986v3).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (rank : Fintype.card (SimpleClass C) = 5) (S : ClosedSimpleClasses ℂ C)

private theorem numbering {n : ℕ} [NeZero n] (r : Fintype.card (SimpleClass C) = n) :
    ∃ e : Fin n ≃ SimpleClass C, e 0 = fusionUnitClass ℂ := by
  let l := (Fintype.equivFinOfCardEq r).symm
  exact ⟨(Equiv.swap 0 (l.symm (fusionUnitClass ℂ))).trans l, by simp⟩

include rank

/-- The simple labels outside a rank-four fusion subcategory form a singleton. -/
theorem near_of_four (S : ClosedSimpleClasses ℂ C) (four : Fintype.card S.Label = 4) :
    ∃ x : SimpleClass C, ∀ i, S.mem i ↔ i ≠ x := by
  have one : Fintype.card {i // ¬ S.mem i} = 1 := by
    rw [Fintype.card_subtype_compl,four,rank]
  obtain ⟨⟨x,hx⟩,unique⟩ := Fintype.card_eq_one_iff.mp one
  refine ⟨x,fun i => ⟨fun h e => hx (e ▸ h),fun ne => ?_⟩⟩
  by_contra miss
  exact ne (congrArg Subtype.val (unique ⟨i,miss⟩))

/-- In rank five a rank-two fusion subcategory must be pointed. -/
theorem pointed_subcategory_two (h : Nat.card (SimpleClass S.Category) = 2) :
    IsPointedTensorCategory (C := S.Category) := by
  by_contra np
  obtain ⟨N⟩ := (RankTwo.nonpointed_iff_fibonacci h).mp np
  obtain ⟨e,he⟩ := numbering rank
  have law := categoryTable_laws ℂ e
  rw [← he, Equiv.symm_apply_apply] at law
  have sub := S.categoryTable_contains e he N.label N.unit
  rw [N.table] at sub
  exact (by decide : ¬ 2 ∣ 5) (even_of_fibonacci law sub)

/-- The only possible rank-three subcategories have pointed or S₃ representation rules. -/
theorem rules_subcategory_three (f : Fin 3 ≃ SimpleClass S.Category)
    (hf : f 0 = fusionUnitClass ℂ) :
    (categoryTable ℂ f).Isomorphic (RankThree.table .pointed) ∨
    (categoryTable ℂ f).Isomorphic (RankThree.table .repS3) := by
  let := SimpleClass.fintype ℂ S.Category
  obtain ⟨a,r⟩ := RankThree.category_classification f hf
  obtain ⟨e,he⟩ := numbering rank
  have law := categoryTable_laws ℂ e
  rw [← he, Equiv.symm_apply_apply] at law
  have sub := S.contains_of_relabels e he (RankThree.table_laws a)
    ((categoryTable_relabels ℂ f).symm.trans r)
  cases a with
  | pointed => exact .inl r
  | repS3 => exact .inr r
  | ising => exact (category_excludes_ising_and_halfE6 e he 0 (.inl rfl) sub).elim
  | evenE6 => exact (category_excludes_ising_and_halfE6 e he 2 (.inr rfl) sub).elim
  | evenSU2Five => exact ((by decide : ¬ 3 ∣ 5) (three_dvd_of_evenSU2Five law sub)).elim

theorem weaklyIntegral_subcategory (h : Nat.card (SimpleClass S.Category) = 2 ∨
    Nat.card (SimpleClass S.Category) = 3) : IsWeaklyIntegralFusion (C := S.Category) ℂ := by
  let := SimpleClass.fintype ℂ S.Category
  rcases h with h | h
  · exact ⟨Fintype.card (SimpleClass S.Category),by
      simpa using (pointed_iff_globalFPDim_eq_rank ℂ).mp (pointed_subcategory_two rank S h)⟩
  · obtain ⟨f,hf⟩ := numbering (Nat.card_eq_fintype_card.symm.trans h)
    apply (RankThree.weaklyIntegral_classification_iff f hf).mpr
    exact (rules_subcategory_three rank S f hf).imp_right Or.inr

omit rank in
/-- A nonunit invertible in a fusion subcategory is one in the ambient category. -/
theorem line_of_subcategory
    (i : SimpleClass S.Category) (ne : i ≠ fusionUnitClass ℂ) (inv : IsTensorInvertible i.rep) :
    ∃ j : SimpleClass C, j ≠ fusionUnitClass ℂ ∧ IsTensorInvertible j.rep ∧ S.mem j := by
  let j := S.simpleEquiv i
  refine ⟨j.val,fun he => ne (S.simpleEquiv.injective ?_),
    (inv.map S.property.ι).of_iso (S.underlyingRepIso i).symm,j.property⟩
  exact Subtype.ext (he.trans S.unit_label.symm)

omit rank [Fintype (SimpleClass C)] in
/-- A nonunit invertible represents a nonidentity unit in the skeleton. -/
theorem nontrivial_units_of_label (j : SimpleClass C) (ne : j ≠ fusionUnitClass ℂ)
    (ji : IsTensorInvertible j.rep) : Nontrivial (Skeleton C)ˣ := by
  let u := ((isTensorInvertible_iff_isUnit _).mp ji).unit
  refine ⟨u,1,fun e => ne ?_⟩
  have eq : toSkeleton j.rep = toSkeleton (𝟙_ C) := congrArg Units.val e
  obtain ⟨iso⟩ := toSkeleton_eq_toSkeleton_iff.mp eq
  exact j.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr
    ⟨iso ≪≫ (fusionUnitClassRepIso ℂ).symm⟩).trans (fusionUnitClass ℂ).of_rep)

/-- Every subcategory of rank two or three supplies a nonunit invertible
inside it. This also locates a transparent one in the small-center case. -/
theorem small_subcategory_line (h : Nat.card (SimpleClass S.Category) = 2 ∨
    Nat.card (SimpleClass S.Category) = 3) :
    ∃ j : SimpleClass C, j ≠ fusionUnitClass ℂ ∧ IsTensorInvertible j.rep ∧ S.mem j := by
  let := SimpleClass.fintype ℂ S.Category
  have find : ∃ i : SimpleClass S.Category, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep := by
    rcases h with h | h
    · have : Nontrivial (SimpleClass S.Category) := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [← Nat.card_eq_fintype_card,h]; decide)
      obtain ⟨i,ne⟩ := exists_ne (fusionUnitClass (C := S.Category) ℂ)
      exact ⟨i,ne,pointed_subcategory_two rank S h _ inferInstance⟩
    · obtain ⟨f,hf⟩ := numbering (Nat.card_eq_fintype_card.symm.trans h)
      have choices : ∃ a, (categoryTable ℂ f).Isomorphic (RankThree.table a) ∧
          2 ∈ RankThree.invertibleLabels a := by
        rcases rules_subcategory_three rank S f hf with t | t
        · exact ⟨.pointed,t,by decide⟩
        · exact ⟨.repS3,t,by decide⟩
      obtain ⟨a,ht,mem⟩ := choices
      obtain ⟨e,he⟩ := ((categoryTable_relabels ℂ f).symm.trans ht).symm
      have eq : categoryTable ℂ e = RankThree.table a := by
        funext i j k
        exact (he _ _ _).symm
      have eu := ((RankThree.table_laws a).simple_labels ℂ e eq).1
      exact ⟨e 2, eu ▸ e.injective.ne (by decide : (2 : Fin 3) ≠ 0),
        (RankThree.model_tensorInvertible_iff a e eu eq 2).mpr mem⟩
  obtain ⟨i,ne,inv⟩ := find
  exact line_of_subcategory S i ne inv

/-- Every subcategory of rank two or three supplies a nontrivial invertible. -/
theorem invertible_of_subcategory (h : Nat.card (SimpleClass S.Category) = 2 ∨
    Nat.card (SimpleClass S.Category) = 3) : Nontrivial (Skeleton C)ˣ := by
  obtain ⟨i,ne,inv,_⟩ := small_subcategory_line rank S h
  exact nontrivial_units_of_label i ne inv

end CatLib.RankFive
