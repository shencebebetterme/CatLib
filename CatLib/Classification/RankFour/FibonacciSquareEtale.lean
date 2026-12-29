/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:52:41 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareDiagonal
public import CatLib.FusionCategory.EtaleTwists
public import CatLib.FusionCategory.EtaleLargeSummand
public import CatLib.FusionCategory.TwoSummandAlgebra
public import CatLib.FusionCategory.Witt.Diagonal
public import CatLib.FusionCategory.Dimension.LagrangianCriterion

/-! # Connected étale algebras on a Fibonacci square

The product of the two generator twists detects the unique exceptional
case. Its factors are oppositely braided, and the canonical diagonal is
then the unique proper algebra. Every proper condensation lands in Vec.
The result includes the nonpositive tensor form.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.SquareFactors

open CategoryTheory MonoidalCategory Limits FusionCenter CondensableAlgebraClass
open TensorCategory DeligneTensorProduct
open scoped goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (P : SquareFactors C) (r : RibbonStructure C)

section Proper
variable {A : C} [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (ne : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A))

include ha ne

/-- The two generators cannot occur, so a nontrivial algebra must
contain their tensor product. -/
theorem diagonal_occurs : Module.finrank ℂ ((P.index 3).rep ⟶ A) ≠ 0 := by
  obtain ⟨s⟩ := P.ribbon
  intro absent
  refine ne (ha.trivial_of_only_unit ?_)
  intro i hi
  obtain ⟨i,rfl⟩ := P.index.surjective i
  have sq := ha.twistScalar_sq_of_occurs s _ hi
  fin_cases i
  · exact P.unit
  · exact ((by decide : ¬ 5 ∣ 2) ((P.primitive s 1 (.inl rfl)).dvd_of_pow_eq_one 2 sq)).elim
  · exact ((by decide : ¬ 5 ∣ 2) ((P.primitive s 2 (.inr rfl)).dvd_of_pow_eq_one 2 sq)).elim
  · exact (hi absent).elim

theorem proper_diagonal_twist : twistScalar ℂ r (P.index 3) = 1 := by
  have sq := ha.twistScalar_sq_of_occurs r _ (P.diagonal_occurs ha ne)
  have five : twistScalar ℂ r (P.index 3) ^ 5 = 1 := by
    rw [P.third_twist, mul_pow, (P.primitive r 1 (.inl rfl)).pow_eq_one,
      (P.primitive r 2 (.inr rfl)).pow_eq_one, one_mul]
  rwa [show 5 = 2 * 2 + 1 from rfl, pow_succ, pow_mul, sq, one_pow, one_mul] at five

/-- The FP dimension bound leaves room for exactly one copy of the
diagonal and one copy of the unit. -/
theorem proper_carrier :
    IsLagrangianAlgebra ℂ A ∧ Nonempty (A ≅ (𝟙_ C) ⊞ (P.index 3).rep) := by
  have diff : ¬ Nonempty ((P.index 3).rep ≅ 𝟙_ C) := by
    rintro ⟨e⟩
    have h : P.index 3 = P.index 0 := by
      rw [P.unit, ← SimpleClass.of_rep (P.index 3), ← SimpleClass.of_rep (fusionUnitClass ℂ)]
      exact SimpleClass.of_eq_iff.mpr ⟨e ≪≫ (fusionUnitClassRepIso ℂ).symm⟩
    exact (by decide : (3 : Fin 4) ≠ 0) (P.index.injective h)
  obtain ⟨j,hj⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (Nat.pos_of_ne_zero (P.diagonal_occurs ha ne))
  obtain ⟨lag,iso⟩ := ha.lagrangian_of_large_summand hj diff P.nondegenerate P.diagonal_square.ge
  exact ⟨lag,⟨(asIso (biprod.desc MonObj.one j)).symm⟩⟩

include P in
theorem proper_condensation :
    letI := LocalModules.braidedFusion ℂ A ha
    IsBraidedEquivalent ℂ (LocalModules A) (FGModuleCat.{0} ℂ) :=
  (isLagrangianAlgebra_iff_local_isBraidedEquivalent ℂ A ha P.nondegenerate).mp
    (P.proper_carrier ha ne).1

end Proper

include P in
/-- Uniqueness as an algebra, including the multiplication. -/
theorem proper_iso {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject ℂ A) (hb : IsConnectedEtaleAlgebraObject ℂ B)
    (na : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) (nb : ¬ Nonempty (Mon.trivial C ≅ Mon.mk B)) :
    Nonempty (Mon.mk A ≅ Mon.mk B) := by
  let J := (P.index 3).rep
  have m (i : Fin 4) (hi : i = 0 ∨ i = 3) :
      Module.finrank ℂ (J ⊗ J ⟶ (P.index i).rep) = 1 := by
    rw [← simple_hom_finrank_swap]
    change categoryTable ℂ P.index 3 3 i = 1
    rw [P.table]
    rcases hi with rfl|rfl <;> decide
  refine TwoSummandAlgebra.Splitting.nonempty_iso_of_separable ℂ (X := J) ?_ ?_
    (m 3 (.inr rfl)) (P.proper_carrier ha na).2.some (P.proper_carrier hb nb).2.some
    ha.1.2 hb.1.2
  · unfold J
    rw [P.thirdFPDim,Real.goldenRatio_sq]
    linarith [Real.goldenRatio_pos]
  · have h := m 0 (.inl rfl)
    rw [P.unit] at h
    exact (Linear.homCongr ℂ (Iso.refl _) (fusionUnitClassRepIso ℂ).symm).finrank_eq.trans h


/-- Opposite braidings give the actual diagonal algebra by transporting
central induction through the product equivalence. The standard model is
chosen solely to form the Deligne product. -/
theorem exists_lagrangian_of_twist (h : twistScalar ℂ r (P.index 3) = 1) :
    ∃ A : Mon C, IsLagrangianAlgebra ℂ A.X := by
  obtain ⟨D,c,f,t,V,e⟩ := P.braided_model
  obtain ⟨s⟩ := V.ribbon
  have hs : twistScalar ℂ s (V.index 3) = 1 := by
    have w := P.twists_eq V r s e
    simp only [twists,Sym2.eq_iff,Subtype.mk.injEq] at w
    rw [P.third_twist] at h
    rw [V.third_twist]
    rcases w with ⟨a,b⟩|⟨a,b⟩
    · rwa [← a,← b]
    · rwa [← b,← a,mul_comm]
  let X := Witt.ofCategory ℂ V.first.Category V.left.nondegenerate
  let Y := Witt.ofCategory ℂ V.second.Category V.right.nondegenerate
  obtain ⟨F⟩ := (@isBraidedEquivalent_iff_nonempty ℂ _ V.first.Category V.second.Category
    _ _ _ _ (reverseBraiding V.first.Category) _ _ _ _ _).mp
    ((V.third_twist_eq_one_iff_reverse s).mp hs)
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨L,lag,_⟩ := (X.tensorProduct Y).diagonal F
  have equiv : IsBraidedEquivalent ℂ (X.tensor Y).C C := V.braided_product.trans e.symm
  obtain ⟨G⟩ := (isBraidedEquivalent_iff_nonempty ℂ _ _).mp equiv
  exact ⟨G.equiv.functor.mapMon.obj L,lag.map G.equiv⟩

include P in
/-- Every Lagrangian algebra here is distinct from the vacuum. -/
theorem lagrangian_ne_vacuum {A : C} [MonObj A] (h : IsLagrangianAlgebra ℂ A) :
    ¬ Nonempty (Mon.trivial C ≅ Mon.mk A) := by
  rintro ⟨e⟩
  have dim := h.2
  have eq : fusionFPDim ℂ A = 1 :=
    (fusionFPDim_iso ℂ ((Mon.forget C).mapIso e.symm)).trans (fusionFPDim_unit ℂ)
  rw [eq,one_pow, P.globalFPDim] at dim
  nlinarith [Real.goldenRatio_pos, sq_nonneg φ]

theorem completelyAnisotropic_iff :
    IsCompletelyAnisotropic ℂ C ↔ twistScalar ℂ r (P.index 3) ≠ 1 := by
  constructor
  · intro a h
    obtain ⟨A,lag⟩ := P.exists_lagrangian_of_twist r h
    exact P.lagrangian_ne_vacuum lag (a A.X lag.1)
  · intro t A m ha
    by_contra ne
    exact t (P.proper_diagonal_twist r ha ne)

theorem card_etale_two (h : twistScalar ℂ r (P.index 3) = 1) :
    Nat.card (CondensableAlgebraClass ℂ C) = 2 := by
  obtain ⟨A,lag⟩ := P.exists_lagrangian_of_twist r h
  have ne := P.lagrangian_ne_vacuum lag
  apply (Nat.card_eq_two_iff' ⊥).mpr
  refine ⟨of lag.1,fun e => ne ((bot_eq_of_iff lag.1).mp e.symm),?_⟩
  intro x
  refine Quotient.inductionOn x ?_
  intro B
  have hb : IsConnectedEtaleAlgebraObject ℂ B.obj.X := B.property
  intro n
  exact (of_eq_of_iff hb lag.1).mpr
    (P.proper_iso hb lag.1 (fun i => n ((bot_eq_of_iff hb).mpr i).symm) ne)

/-- The two classes for opposite factors are the unit and the diagonal.
All other pairs of tensor and braiding parameters have only the unit. -/
theorem card_etale :
    Nat.card (CondensableAlgebraClass ℂ C) =
      if twistScalar ℂ r (P.index 1) * twistScalar ℂ r (P.index 2) = 1 then 2 else 1 := by
  rw [← P.third_twist]
  split
  · exact P.card_etale_two r ‹_›
  · exact completelyAnisotropic_iff_card.mp ((P.completelyAnisotropic_iff r).mpr ‹_›)

end CatLib.Fibonacci.SquareFactors
