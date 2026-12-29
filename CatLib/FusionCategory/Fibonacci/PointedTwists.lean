/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:47:51 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.PointedFactors
public import CatLib.FusionCategory.Deligne.BraidedFactorization
public import CatLib.Classification.RankTwo.FibonacciBraided
public import CatLib.Classification.RankFour.Modular.Primality
public import CatLib.Modular.FactorTwists
public import CatLib.Modular.MugerCriterion

/-! # Twists of the four simples in the Fibonacci times C₂ rule

The two generators centralize each other independently of the ribbon
structure. Modularity forces the square of the invertible twist to be
minus one. In particular no nonunit label has trivial squared twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci.PointedFactors
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (P : PointedFactors C) (r : RibbonStructure C)

theorem twist_fibonacci : IsPrimitiveRoot (twistScalar ℂ r (P.index 3)) 5 := by
  let := Fintype.ofEquiv _ P.index
  have h := P.fibonacci.primitive ((P.factor 1).restrictRibbon r)
  have e := Transitive.factor_twist r (P.factor 1) (P.labels 1 1)
  rw [P.label] at e
  exact (show twistScalar ℂ r (P.index 3) = _ from e).symm ▸ h

theorem twist_mixed : twistScalar ℂ r (P.index 2) =
    twistScalar ℂ r (P.index 3) * twistScalar ℂ r (P.index 1) := by
  let := Fintype.ofEquiv _ P.index
  have hi : (P.factor 1).mem (P.index 3) := .inr rfl
  have hj : (P.factor 0).mem (P.index 1) := .inr rfl
  have hj' := ((P.factor 0).simple_rep _).mpr hj
  have c : Centralizes (P.index 3).rep (P.index 1).rep := P.central hi _ hj'
  let := simple_tensorProduct P.exact_pair.2 (((P.factor 1).simple_rep _).mpr hi) hj'
  have pos : 0 < categoryTable ℂ P.index 3 1 2 := by rw [P.table]; decide
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let := isIso_of_hom_simple hf
  exact central_pair_twist r _ _ _ c (asIso f)

theorem twist_pointed (hm : r.IsModular ℂ) :
    twistScalar ℂ r (P.index 1) ^ 2 = -1 := by
  let := Fintype.ofEquiv _ P.index
  let T := P.factor 0
  let := BraidedFusionCategory.ofExisting ℂ T.Category
  have nd := P.exact_pair.1.nondegenerate_right P.central
    (r.isModular_iff_isMugerNondegenerate.mp hm)
  have u : (r.pullback T.property.ι).IsModular ℂ :=
    (r.pullback T.property.ι).isModular_iff_isMugerNondegenerate.mpr nd
  have ne : P.index 1 ≠ fusionUnitClass ℂ := by rw [← P.unit]; exact P.index.injective.ne (by decide)
  have mem (i : SimpleClass C) : T.mem i ↔ i = fusionUnitClass ℂ ∨ i = P.index 1 := by
    rw [← P.unit]; rfl
  apply (T.modular_pair (r := r) u _ ne mem).2.2
  change categoryTable ℂ P.index 1 1 1 = 0
  rw [P.table]
  decide

theorem twist_sq_ne_one (hm : r.IsModular ℂ) (i : Fin 4) (hi : i ≠ 0) :
    twistScalar ℂ r (P.index i) ^ 2 ≠ 1 := by
  have nt := P.twist_fibonacci r
  fin_cases i
  · exact (hi rfl).elim
  · change twistScalar ℂ r (P.index 1) ^ 2 ≠ 1
    rw [P.twist_pointed r hm]
    norm_num
  · change twistScalar ℂ r (P.index 2) ^ 2 ≠ 1
    rw [P.twist_mixed r,mul_pow,P.twist_pointed r hm]
    intro h
    apply nt.pow_ne_one_of_pos_of_lt (by decide : (2 * 2 : ℕ) ≠ 0) (by decide)
    rw [pow_mul]
    linear_combination (1 - twistScalar ℂ r (P.index 3) ^ 2) * h
  · exact nt.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide)

end CatLib.Fibonacci.PointedFactors
