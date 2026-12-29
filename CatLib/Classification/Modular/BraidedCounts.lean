/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:27:08 +08:00
-/
module

public import CatLib.Classification.Modular.BraidedUniverses
public import CatLib.Classification.Modular.LowRankCounts
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Classification.RankFive.BraidedSphericality

/-!
# Ribbon existence and nondegenerate braided classes in low rank

Up to rank four sphericality is unconditional, even before choosing
a braiding. In rank five every nondegenerate braiding admits a ribbon.
The classification and its counts therefore apply to nondegenerate
braided equivalence classes without any assumption about twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory FusionCenter FusionTable PrimeModularRule
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v w
variable {n : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]


/-- No nondegeneracy is needed for ribbon existence through rank four. -/
theorem ribbon_through_four (h : Nat.card (SimpleClass C) ≤ 4) :
    Nonempty (RibbonStructure C) := by
  by_cases four : Nat.card (SimpleClass C) = 4
  · obtain ⟨p,hp⟩ := RankFour.spherical_of_rank_four four
    exact ⟨ribbonOfSphericalPivot ℂ p hp⟩
  let := BraidedFusionCategory.ofExisting ℂ C
  by_cases lo : 2 ≤ Nat.card (SimpleClass C)
  · exact ModularRankModel.exists_ribbon_small lo (by omega) { carrier := C, rank := rfl }
  let := SimpleClass.fintype ℂ C
  have one : Fintype.card (SimpleClass C) ≤ 1 := by
    rw [← Nat.card_eq_fintype_card]
    omega
  let := Fintype.card_le_one_iff_subsingleton.mp one
  let : Unique (SimpleClass C) := ⟨⟨fusionUnitClass ℂ⟩,fun i => Subsingleton.elim _ _⟩
  have weak : IsWeaklyIntegralFusion (C := C) ℂ := by
    refine ⟨1,?_⟩
    rw [fusionGlobalFPDim_eq_sum,Fintype.sum_unique]
    change fusionFPDim ℂ (fusionUnitClass (C := C) ℂ).rep ^ 2 = _
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
    norm_num
  obtain ⟨p,hp⟩ := BalancedCover.spherical_of_weaklyIntegral C weak
  exact ⟨ribbonOfSphericalPivot ℂ p hp⟩


/-- Every nondegenerate braiding in rank at most five carries a ribbon. -/
theorem ribbon_through_five (nd : IsMugerNondegenerate C)
    (h : Nat.card (SimpleClass C) ≤ 5) : Nonempty (RibbonStructure C) := by
  by_cases low : Nat.card (SimpleClass C) ≤ 4
  · exact ribbon_through_four low
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨p,hp⟩ := (RankFive.spherical_and_pseudoUnitary_of_nondegenerate nd
    (by omega)).1
  exact ⟨ribbonOfSphericalPivot ℂ p hp⟩

/-- Equivalently, nondegeneracy is detected by existence of a modular ribbon. -/
theorem nondegenerate_iff_modular_ribbon (h : Nat.card (SimpleClass C) ≤ 5) :
    IsMugerNondegenerate C ↔ ∃ r : RibbonStructure C, r.IsModular ℂ := by
  let := BraidedFusionCategory.ofExisting ℂ C
  constructor
  · intro nd
    obtain ⟨r⟩ := ribbon_through_five nd h
    exact ⟨r,r.isModular_of_isMugerNondegenerate ℂ nd⟩
  · rintro ⟨r,hr⟩
    exact r.isMugerNondegenerate_of_isModular ℂ hr

theorem nondegenerate_unique (lo : 2 ≤ n) (hi : n ≤ 5) (nd : IsMugerNondegenerate C)
    (h : Nat.card (SimpleClass C) = n) :
    ∃! i, Relabels (categoryRule ℂ C) (rows n i).table := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨r,hr⟩ := (nondegenerate_iff_modular_ribbon (h.le.trans hi)).mp nd
  exact unique lo hi hr h


/-- All nondegenerate braided classes, disjointly split by the actual fusion rule. -/
def nondegenerateClasses (lo : 2 ≤ n) (hi : n ≤ 5) :
    BraidedRankModel.Nondegenerate.Classes.{u,v} n ≃
      Σ i, Quotient (BraidedRealization.nondegenerateSetoid.{u,v} (rows n i).laws) :=
  BraidedRankModel.Nondegenerate.classesEquiv (rows n) (rank lo hi) (separated lo hi)
    (fun P => (nondegenerate_unique lo hi P.property P.val.rank).exists)

/-- The modular representatives and the nondegenerate braided categories
give identical braided classifications in arbitrary object and morphism universes. -/
def nondegenerateEquiv (hi : n ≤ 5) :
    ModularRankModel.BraidedClasses.{w} n ≃ BraidedRankModel.Nondegenerate.Classes.{u,v} n :=
  (ModularRankModel.underlyingBraidedEquiv
    (fun P => ribbon_through_five P.property (P.val.rank.le.trans hi))).trans
      (BraidedRankModel.Nondegenerate.classesResize n)

/-- The first component of the modular count therefore counts all
nondegenerate braided categories. -/
theorem nondegenerate_count (hi : n ≤ 5) :
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} n) = (counts n).1 :=
  Nat.card_congr (nondegenerateEquiv.{u,v,1} hi).symm


theorem nondegenerate_count_four :
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 4) = 33 :=
  (nondegenerate_count (by decide : 4 ≤ 5)).trans (congrArg Prod.fst counts_four)

theorem nondegenerate_count_five :
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 5) = 22 :=
  (nondegenerate_count le_rfl).trans (congrArg Prod.fst counts_five)

theorem exact_nondegenerate_counts :
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 2) = 6 ∧
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 3) = 16 ∧
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 4) = 33 ∧
    Nat.card (BraidedRankModel.Nondegenerate.Classes.{u,v} 5) = 22 :=
  ⟨(nondegenerate_count (by decide : 2 ≤ 5)).trans (congrArg Prod.fst counts_two),
    (nondegenerate_count (by decide : 3 ≤ 5)).trans (congrArg Prod.fst counts_three),
    nondegenerate_count_four,nondegenerate_count_five⟩


theorem forgetRibbon_surjective (hi : n ≤ 5) :
    Function.Surjective (ModularRankModel.forgetRibbon.{u} (n := n)) :=
  (ModularRankModel.forgetRibbon_surjective_iff n).mpr
    fun P => ribbon_through_five P.property (P.val.rank.le.trans hi)

/-- A sharp bound for any family of nondegenerate braided categories.
Repetitions do not affect the criterion for exhaustiveness. -/
theorem nondegenerate_family_card {ι : Type*} {B : ι → Type*}
    [∀ i, Category* (B i)] [∀ i, FusionCategory ℂ (B i)] [∀ i, BraidedCategory (B i)]
    (hi : n ≤ 5) (nd : ∀ i, IsMugerNondegenerate (B i))
    (rank : ∀ i, Nat.card (SimpleClass (B i)) = n) :
    Nat.card (Quotient (LinearBraidedEquivalence.familySetoid ℂ B)) ≤ (counts n).1 ∧
      (Nat.card (Quotient (LinearBraidedEquivalence.familySetoid ℂ B)) = (counts n).1 ↔
        ∀ P : BraidedRankModel.Nondegenerate.{u,v} n,
          ∃ i, TensorCategory.IsBraidedEquivalent ℂ (B i) P.val.carrier) := by
  choose r hr using fun i => (nondegenerate_iff_modular_ribbon ((rank i).le.trans hi)).mp (nd i)
  obtain ⟨bound,sharp⟩ := ModularRankModel.braided_family_card hr rank
  refine ⟨bound,sharp.trans ?_⟩
  constructor

  · intro cover P
    obtain ⟨s,hs⟩ := (nondegenerate_iff_modular_ribbon (P.val.rank.le.trans hi)).mp P.property
    obtain ⟨Q,E,_⟩ := ModularRankModel.exists_standard hs P.val.rank
    obtain ⟨i,h⟩ := cover Q
    exact ⟨i,h.trans ((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩)⟩
  · intro cover P
    let d := ModularRankModel.toNondegenerate P
    obtain ⟨Q,E⟩ := BraidedRankModel.Nondegenerate.exists_model_in.{u,v} d.property d.val.rank
    obtain ⟨i,h⟩ := cover Q
    exact ⟨i,h.trans ((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ _ _).mpr E)⟩

end CatLib.LowRankModular
