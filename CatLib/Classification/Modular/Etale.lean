/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:32:01 +08:00
-/
module

public import CatLib.Classification.Modular.Categorical
public import CatLib.Classification.Modular.LowRankRows
public import CatLib.Classification.Modular.Pointed.Catalog
public import CatLib.Classification.Modular.Pointed.Etale
public import CatLib.Classification.RankFour.FibonacciSquareEtale
public import CatLib.Classification.RankFive.AdjointThreeTwists
public import CatLib.Classification.RankTwo.FibonacciEtale
public import CatLib.FusionCategory.Dimension.LagrangianCriterion
public import CatLib.FusionCategory.Fermionic.IsingEtale
public import CatLib.FusionCategory.Fibonacci.PointedTwists
public import CatLib.Models.Ising.FusionRules
public import CatLib.Models.SlTwo.EvenEtale
public import CatLib.Models.SlTwo.LevelFour.Etale

/-! # Connected étale algebras in modular categories of ranks two through five

For prime categories there are exactly two exceptions to complete
anisotropy. The toric code has two proper classes, both Lagrangian. Each
realization of the SU(2) rule at level four has one proper class and its
local category is pointed of rank three. The two further exceptions for
nonprime categories are the double semion and a Fibonacci square with
oppositely braided factors. The proof uses no positivity.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter ModularData LowRankPointed PrimeModularRule
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The hyperbolic plane over the elementary abelian group of order four. -/
def LowRankPointed.Label.toric : LowRankPointed.Label := ⟨.kleinFour,0⟩

private theorem prime_counts : ∀ a : LowRankPointed.Label, a.Prime →
    a.etaleCount = 1 ∨ (a = LowRankPointed.Label.toric ∧ a.etaleCount = 3) := by
  decide +kernel

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

private theorem labelled {n : ℕ} {t : FusionTable n}
    (h : FusionTable.Relabels (categoryRule ℂ C) t) :
    ∃ e : Fin n ≃ SimpleClass C, categoryTable ℂ e = t := by
  obtain ⟨e,w⟩ := h.symm
  exact ⟨e,funext fun i => funext fun j => funext fun l => (w i j l).symm⟩

private theorem even_of_relabels {m : ℕ} (pos : 0 < m)
    (h : FusionTable.Relabels (categoryRule ℂ C) (psu2Rule m)) :
    IsCompletelyAnisotropic ℂ C := by
  obtain ⟨e,w⟩ := labelled (h.trans (FusionTable.relabels_reindex
    (SlTwo.evenTable (2 * m + 1)) (evenLabels m)))
  exact SlTwo.even_anisotropic (ℓ := 2 * m + 1) (by omega) (by omega) e w

/-- Among the nonpointed standard rules, only SU(2) at level four
can support a proper connected étale algebra. -/
theorem nonpointed_standard_etale (s : ModularData.IsStandardRule (categoryRule ℂ C))
    (nd : IsMugerNondegenerate C) (r : RibbonStructure C)
    (np : ¬ IsPointedTensorCategory (C := C)) :
    IsCompletelyAnisotropic ℂ C ∨
      ∃ e : SlTwo.Weight 4 ≃ SimpleClass C, categoryTable ℂ e = SlTwo.table 4 := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨a,h⟩ := s
  cases a with
  | fibonacci =>
    exact Or.inl (RankTwo.completelyAnisotropic_of_nonpointed
      ((Nat.card_congr h.choose).trans (Nat.card_fin 2)) np)
  | cyclicTwo => exact (np (Shape.cyclicTwo.groupOfSimples h).choose_spec.isPointed).elim
  | cyclicThree => exact (np (Shape.cyclicThree.groupOfSimples h).choose_spec.isPointed).elim
  | cyclicFour => exact (np (Shape.cyclicFour.groupOfSimples h).choose_spec.isPointed).elim
  | kleinFour => exact (np (Shape.kleinFour.groupOfSimples h).choose_spec.isPointed).elim
  | cyclicFive => exact (np (Shape.cyclicFive.groupOfSimples h).choose_spec.isPointed).elim
  | ising =>
    obtain ⟨d,n⟩ := Ising.marking_iff.mp
      ((categorification_iff_relabels ℂ (RankThree.table_laws .ising)).mpr h)
    exact Or.inl (completelyAnisotropic_of_four_nonpointed d n)
  | adjointFive =>
    exact Or.inl (even_of_relabels (m := 2) (by decide) (h.trans adjointFive_labels))
  | adjointSeven =>
    exact Or.inl (even_of_relabels (m := 3) (by decide) (h.trans adjointSeven_labels))
  | adjointNine =>
    exact Or.inl (even_of_relabels (m := 4) (by decide) (h.trans adjointNine_labels))
  | suTwoFour => exact Or.inr (labelled (h.trans suTwoFour_labels))
  | adjointThreeFour =>
    obtain ⟨e,w⟩ := labelled h
    exact Or.inl (RankFive.adjoint_anisotropic ℂ e w nd r)

namespace RibbonStructure

variable {r : RibbonStructure C} (hp : r.IsPrimeModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)
include hp lo hi

private theorem IsPrimeModular.small_standard : ModularData.IsStandardRule (categoryRule ℂ C) := by
  let := SimpleClass.fintype ℂ C
  rw [Nat.card_eq_fintype_card] at lo hi
  exact hp.isStandardRule lo hi

/-- Complete classification by the size of the algebra class set.
The exceptional cases carry an actual braided equivalence or a labeling
to which the level-four comparison applies. -/
theorem IsPrimeModular.etale_classification :
    (IsCompletelyAnisotropic ℂ C ∧ Nat.card (CondensableAlgebraClass ℂ C) = 1) ∨
    (Nonempty (LinearBraidedEquivalence ℂ Label.toric.Model C) ∧
      Nat.card (CondensableAlgebraClass ℂ C) = 3) ∨
    ((∃ e : SlTwo.Weight 4 ≃ SimpleClass C, categoryTable ℂ e = SlTwo.table 4) ∧
      Nat.card (CondensableAlgebraClass ℂ C) = 2) := by
  let := SimpleClass.fintype ℂ C
  have hm := ((r.isPrimeModular_iff (k := ℂ)).mp hp).1
  have nd := r.isMugerNondegenerate_of_isModular ℂ hm
  by_cases pt : IsPointedTensorCategory (C := C)
  · let := PointedFusionCategory.ofExisting ℂ C pt
    obtain ⟨a,⟨E⟩,u⟩ := LowRankPointed.braided_classification nd lo hi
    have p : a.Prime := (Label.prime_of_equivalent (a := a) ⟨E⟩ hm).mpr hp
    rcases prime_counts a p with one | ⟨rfl,three⟩
    · exact .inl ⟨(a.anisotropic_iff E).mpr one,(a.card_etale E).trans one⟩
    · exact .inr (.inl ⟨⟨E⟩,(Label.toric.card_etale E).trans three⟩)
  · rcases nonpointed_standard_etale (hp.small_standard lo hi) nd r pt with h | ⟨e,h⟩
    · exact .inl ⟨h,completelyAnisotropic_iff_card.mp h⟩
    · exact .inr (.inr ⟨⟨e,h⟩,SlTwo.LevelFour.card_etale e h⟩)

theorem IsPrimeModular.card_etale_le_three : Nat.card (CondensableAlgebraClass ℂ C) ≤ 3 := by
  rcases hp.etale_classification lo hi with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> omega


/-- Proper condensation always uses dimension two. In rank four it
lands in finite-dimensional vector spaces. In rank five it lands in a
uniquely specified braided row of the pointed list of order three. -/
theorem IsPrimeModular.proper_condensation {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject ℂ A) (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := LocalModules.braidedFusion ℂ A ha
    letI := (LocalModules.braidedFusion ℂ A ha).rigid
    fusionFPDim ℂ A = 2 ∧
      ((Nat.card (SimpleClass C) = 4 ∧ IsLagrangianAlgebra ℂ A ∧
        TensorCategory.IsBraidedEquivalent ℂ (LocalModules A) (FGModuleCat.{0} ℂ)) ∨
       (Nat.card (SimpleClass C) = 5 ∧ Nat.card (SimpleClass (RightModules A)) = 4 ∧
        Nat.card (SimpleClass (LocalModules A)) = 3 ∧
        ∃! a : LowRankPointed.Label,
          Nonempty (LinearBraidedEquivalence ℂ a.Model (LocalModules A)))) := by
  let := SimpleClass.fintype ℂ C
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  have hm := ((r.isPrimeModular_iff (k := ℂ)).mp hp).1
  have nd := r.isMugerNondegenerate_of_isModular ℂ hm
  by_cases pt : IsPointedTensorCategory (C := C)
  · let := PointedFusionCategory.ofExisting ℂ C pt
    obtain ⟨rank,d,lag,_⟩ := LowRankPointed.proper_condensation nd hi ha ne
    exact ⟨d,.inl ⟨rank,lag,(isLagrangianAlgebra_iff_local_isBraidedEquivalent ℂ A ha nd).mp lag⟩⟩
  · rcases nonpointed_standard_etale (hp.small_standard lo hi) nd r pt with h | ⟨e,h⟩
    · exact (ne (h A ha)).elim
    obtain ⟨d,n,_,l,p,b⟩ := SlTwo.LevelFour.proper_condensation e h ha ne
    let := PointedFusionCategory.ofExisting ℂ (LocalModules A) p
    exact ⟨d,.inr ⟨(Nat.card_congr e.symm).trans (Nat.card_fin 5),n,l,
      LowRankPointed.braided_classification b (by omega) (by omega)⟩⟩

omit hp lo hi in
/-- Modularity alone forces complete anisotropy in ranks two and three. -/
theorem IsModular.anisotropic_of_rank_two_or_three (hm : r.IsModular ℂ)
    (rank : Nat.card (SimpleClass C) = 2 ∨ Nat.card (SimpleClass C) = 3) :
    IsCompletelyAnisotropic ℂ C := by
  have p : Nat.Prime (Nat.card (SimpleClass C)) := by rcases rank with h | h <;> rw [h] <;> decide
  have hp := isPrimeModular_of_prime_rank hm p
  intro A m ha
  by_contra ne
  rcases (hp.proper_condensation (by omega) (by omega) ha ne).2 with ⟨h,_⟩ | ⟨h,_⟩ <;> omega

end RibbonStructure

/-- The product of the two semions with opposite braidings. -/
def LowRankPointed.Label.doubleSemion : LowRankPointed.Label := ⟨.kleinFour,3⟩

private theorem nonprime_counts : ∀ a : LowRankPointed.Label, ¬ a.Prime →
    a.etaleCount = 1 ∨ (a = Label.doubleSemion ∧ a.etaleCount = 2) := by
  decide +kernel

theorem Fibonacci.PointedFactors.completelyAnisotropic (P : Fibonacci.PointedFactors C)
    {r : RibbonStructure C} (hm : r.IsModular ℂ) : IsCompletelyAnisotropic ℂ C := by
  apply completelyAnisotropic_of_twist_square r
  intro i sq
  obtain ⟨i,rfl⟩ := P.index.surjective i
  have z : i = 0 := Classical.byContradiction fun h => P.twist_sq_ne_one r hm i h sq
  rw [z,P.unit]

namespace RibbonStructure.IsModular
open CondensableAlgebraClass

variable {r : RibbonStructure C} (m : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card (SimpleClass C)) (hi : Nat.card (SimpleClass C) ≤ 5)
include m lo hi

private theorem nonprime_cases (p : ¬ r.IsPrimeModular ℂ) :
    IsCompletelyAnisotropic ℂ C ∨ IsPointedTensorCategory (C := C) ∨
      ∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = RankFour.Model.fibonacciSquared.table ∧
        twistScalar ℂ r (e 3) = 1 := by
  let := SimpleClass.fintype ℂ C
  have four : Nat.card (SimpleClass C) = 4 := by
    by_contra n
    apply p
    apply isPrimeModular_of_prime_rank m
    interval_cases Nat.card (SimpleClass C) <;> first | decide | contradiction
  obtain ⟨i,hi,h⟩ := LowRankModular.nonprime_cover m four p
  rcases hi with rfl|rfl|rfl
  · exact .inr (.inl (Shape.kleinFour.groupOfSimples h).choose_spec.isPointed)
  · obtain ⟨e,t⟩ := labelled h
    exact .inl ((⟨e,t⟩ : Fibonacci.PointedFactors C).completelyAnisotropic m)
  · obtain ⟨e,t⟩ := labelled h
    let P : Fibonacci.SquareFactors C := ⟨e,t⟩
    by_cases u : twistScalar ℂ r (P.index 3) = 1
    · exact .inr (.inr ⟨e,t,u⟩)
    exact .inl ((P.completelyAnisotropic_iff r).mpr u)

/-- The full list for modular categories of rank two through five.
The only counts other than one occur for the two indicated pointed
braidings, the level-four SU(2) rule, and the opposite Fibonacci pair. -/
theorem etale_classification :
    (Nat.card (CondensableAlgebraClass ℂ C) = 1 ∧ IsCompletelyAnisotropic ℂ C) ∨
    (Nat.card (CondensableAlgebraClass ℂ C) = 3 ∧
      Nonempty (LinearBraidedEquivalence ℂ Label.toric.Model C)) ∨
    (Nat.card (CondensableAlgebraClass ℂ C) = 2 ∧
      (Nonempty (LinearBraidedEquivalence ℂ Label.doubleSemion.Model C) ∨
        (∃ e : SlTwo.Weight 4 ≃ SimpleClass C, categoryTable ℂ e = SlTwo.table 4) ∨
        (∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = RankFour.Model.fibonacciSquared.table ∧
          twistScalar ℂ r (e 3) = 1))) := by
  by_cases p : r.IsPrimeModular ℂ
  · rcases p.etale_classification lo hi with ⟨a,h⟩|⟨e,h⟩|⟨e,h⟩
    · exact .inl ⟨h,a⟩
    · exact .inr (.inl ⟨h,e⟩)
    exact .inr (.inr ⟨h,.inr (.inl e)⟩)
  rcases m.nonprime_cases lo hi p with a|pt|⟨e,t,u⟩
  · exact .inl ⟨completelyAnisotropic_iff_card.mp a,a⟩
  · let := PointedFusionCategory.ofExisting ℂ C pt
    have nd := r.isMugerNondegenerate_of_isModular ℂ m
    obtain ⟨a,⟨E⟩,_⟩ := LowRankPointed.braided_classification nd lo hi
    have n := mt (Label.prime_of_equivalent (a := a) ⟨E⟩ m).mp p
    rcases nonprime_counts a n with one | ⟨rfl,two⟩
    · exact .inl ⟨(a.card_etale E).trans one,(a.anisotropic_iff E).mpr one⟩
    exact .inr (.inr ⟨(Label.doubleSemion.card_etale E).trans two,.inl ⟨E⟩⟩)
  · let := SimpleClass.fintype ℂ C
    let P : Fibonacci.SquareFactors C := ⟨e,t⟩
    exact .inr (.inr ⟨P.card_etale_two r u,.inr (.inr ⟨e,t,u⟩)⟩)

/-- A sharp uniform bound, attained by the toric code. -/
theorem card_etale_le_three : Nat.card (CondensableAlgebraClass ℂ C) ≤ 3 := by
  rcases m.etale_classification lo hi with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

/-- Three classes characterize the toric code up to a linear braided equivalence. -/
theorem card_etale_eq_three_iff :
    Nat.card (CondensableAlgebraClass ℂ C) = 3 ↔
      Nonempty (LinearBraidedEquivalence ℂ Label.toric.Model C) := by
  constructor
  · intro c
    rcases m.etale_classification lo hi with ⟨h,_⟩|⟨_,e⟩|⟨h,_⟩
    · omega
    · exact e
    · omega
  · rintro ⟨E⟩
    exact Label.toric.card_etale E

/-- The three ways to have exactly one nontrivial algebra class. -/
theorem card_etale_eq_two_iff :
    Nat.card (CondensableAlgebraClass ℂ C) = 2 ↔
      Nonempty (LinearBraidedEquivalence ℂ Label.doubleSemion.Model C) ∨
        (∃ e : SlTwo.Weight 4 ≃ SimpleClass C, categoryTable ℂ e = SlTwo.table 4) ∨
        (∃ e : Fin 4 ≃ SimpleClass C, categoryTable ℂ e = RankFour.Model.fibonacciSquared.table ∧
          twistScalar ℂ r (e 3) = 1) := by
  constructor
  · intro c
    rcases m.etale_classification lo hi with ⟨h,_⟩|⟨h,_⟩|⟨_,e⟩
    · omega
    · omega
    · exact e
  · intro cases
    rcases cases with b|⟨e,h⟩|⟨e,h,t⟩
    · exact Label.doubleSemion.card_etale b.some
    · exact SlTwo.LevelFour.card_etale e h
    · let := SimpleClass.fintype ℂ C
      exact (⟨e,h⟩ : Fibonacci.SquareFactors C).card_etale_two r t

/-- A proper condensation from rank four always gives vector spaces.
From rank five its right modules have rank four and its local category is
braided equivalent to a unique pointed model of rank three. -/
theorem proper_condensation {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := LocalModules.braidedFusion ℂ A ha
    letI := (LocalModules.braidedFusion ℂ A ha).rigid
    (Nat.card (SimpleClass C) = 4 ∧
      (fusionFPDim ℂ A = 2 ∨ fusionFPDim ℂ A = 2 + Real.goldenRatio) ∧
      IsLagrangianAlgebra ℂ A ∧
      TensorCategory.IsBraidedEquivalent ℂ (LocalModules A) (FGModuleCat.{0} ℂ)) ∨
    (Nat.card (SimpleClass C) = 5 ∧ fusionFPDim ℂ A = 2 ∧
      Nat.card (SimpleClass (RightModules A)) = 4 ∧ Nat.card (SimpleClass (LocalModules A)) = 3 ∧
      ∃! a : LowRankPointed.Label,
        Nonempty (LinearBraidedEquivalence ℂ a.Model (LocalModules A))) := by
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  by_cases p : r.IsPrimeModular ℂ
  · obtain ⟨d,h⟩ := p.proper_condensation lo hi ha ne
    rcases h with ⟨four,t⟩|⟨five,t⟩
    · exact .inl ⟨four,.inl d,t⟩
    exact .inr ⟨five,d,t⟩
  rcases m.nonprime_cases lo hi p with a|pt|⟨e,t,_⟩
  · exact (ne (a A ha)).elim
  · let := PointedFusionCategory.ofExisting ℂ C pt
    have nd := r.isMugerNondegenerate_of_isModular ℂ m
    obtain ⟨rank,d,lag,_⟩ := LowRankPointed.proper_condensation nd hi ha ne
    exact .inl ⟨rank,.inl d,lag,(isLagrangianAlgebra_iff_local_isBraidedEquivalent ℂ A ha nd).mp lag⟩
  · let := SimpleClass.fintype ℂ C
    let P : Fibonacci.SquareFactors C := ⟨e,t⟩
    obtain ⟨lag,⟨i⟩⟩ := P.proper_carrier ha ne
    refine .inl ⟨(Nat.card_congr e.symm).trans (Nat.card_fin 4),.inr ?_,lag,
      P.proper_condensation ha ne⟩
    rw [fusionFPDim_iso ℂ i, fusionFPDim_bicone ℂ
      (Limits.BinaryBiproduct.bicone (𝟙_ C) (P.index 3).rep) Limits.biprod.total,
      fusionFPDim_unit, P.thirdFPDim, Real.goldenRatio_sq]
    ring

private theorem proper_dim_eq {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject ℂ A) (hb : IsConnectedEtaleAlgebraObject ℂ B)
    (na : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) (nb : ¬ Nonempty (Mon.trivial C ≅ Mon.mk B)) :
    fusionFPDim ℂ A = fusionFPDim ℂ B := by
  rcases m.proper_condensation lo hi ha na with ⟨a,_,sa,_⟩|⟨a,da,_⟩ <;>
    rcases m.proper_condensation lo hi hb nb with ⟨b,_,sb,_⟩|⟨b,db,_⟩
  · have eq := sa.2.trans sb.2.symm
    nlinarith [fusionFPDim_pos_of_nonzero ℂ A ha.not_isZero,
      fusionFPDim_pos_of_nonzero ℂ B hb.not_isZero]
  · omega
  · omega
  · exact da.trans db.symm

/-- The only strict embeddings start at the vacuum. This also separates
the two proper classes of the toric code in the algebra order. -/
theorem condensable_le_iff (x y : CondensableAlgebraClass ℂ C) :
    x ≤ y ↔ x = ⊥ ∨ x = y := by
  refine Quotient.inductionOn₂ x y ?_
  intro X Y
  have ha : IsConnectedEtaleAlgebraObject ℂ X.obj.X := X.property
  have hb : IsConnectedEtaleAlgebraObject ℂ Y.obj.X := Y.property
  change of ha ≤ of hb ↔ of ha = ⊥ ∨ of ha = of hb
  constructor
  · intro le
    by_cases e : of ha = ⊥
    · exact .inl e
    right
    have na := mt (bot_eq_of_iff ha).mpr (Ne.symm e)
    have nb : ¬ Nonempty (Mon.trivial C ≅ Mon.mk Y.obj.X) := by
      intro iso
      exact e (le_bot_iff.mp (le.trans ((bot_eq_of_iff hb).mpr iso).ge))
    by_contra neq
    have gt := strictMono_fpDim (lt_of_le_of_ne le neq)
    rw [fpDim_of,fpDim_of,m.proper_dim_eq lo hi ha hb na nb] at gt
    exact lt_irrefl _ gt
  · rintro (e|e) <;> simp [e]

/-- A second condensation after any proper first step is necessarily
the vacuum condensation. -/
theorem local_anisotropic_of_proper {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject ℂ A) (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := ha.1.1
    letI := LocalModules.braidedFusion ℂ A ha
    letI := (LocalModules.braidedFusion ℂ A ha).rigid
    IsCompletelyAnisotropic ℂ (LocalModules A) := by
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  apply (LocalModules.anisotropic_iff_maximal ℂ A ha).mpr
  intro x le
  exact ((m.condensable_le_iff lo hi _ _).mp le).resolve_left
    (fun e => ne ((bot_eq_of_iff ha).mp e.symm)) |>.ge

end RibbonStructure.IsModular
end CatLib
