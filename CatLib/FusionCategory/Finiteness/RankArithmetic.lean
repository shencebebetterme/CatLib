/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:30:36 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModularTwists
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral
public import CatLib.FusionCategory.Dimension.Cauchy
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.NumberTheory.RankUnitEquation
public import CatLib.NumberTheory.RealCyclotomicIntersection
public import CatLib.NumberTheory.IndicatorNumberField

/-! # The proper S-unit equation attached to modular categories

At rank `n` we work in one cyclotomic field `K` at the common twist period `N`.
The categorical Cauchy theorem puts the inverse of the global dimension in
the ring of integers away from `N`. Integrality of the formal codegrees
then makes `|dᵢ|² / ∑ⱼ |dⱼ|²` an `S`-unit, where `S` consists of the primes
of `K` over divisors of `N`. The Perron character occurs in the Hopf-link
matrix even when the ribbon dimensions do not give that character.

Compare Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, §3.2, proof of Theorem 3.1, https://arxiv.org/abs/1310.7050.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

/-- A common period for the center twists at modular rank `n`. -/
def rankConductor (n : ℕ) := galoisPeriodBound (n^2)

theorem rankConductor_pos (n : ℕ) : 0 < rankConductor n := galoisPeriodBound_pos _

/-- The cyclotomic field `ℚ(ζ_N)` with `N = rankConductor n`. -/
def rankField (n : ℕ) : IntermediateField ℚ ℂ := indicatorValueField ℂ (rankConductor n)

instance rankField.numberField (n : ℕ) : NumberField (rankField n) :=
  indicatorValueField_numberField ℂ (rankConductor_pos n)

/-- The subgroup of units with trivial valuation away from the rank conductor. -/
def rankUnits (n : ℕ) : Subgroup (rankField n)ˣ :=
  (SUnits.primesOver (rankField n) (rankConductor n)).unit (rankField n)

/-- One finitely generated group works simultaneously for all categories of rank `n`. -/
theorem rankUnits_fg (n : ℕ) : (rankUnits n).FG :=
  (Group.fg_iff_subgroup_fg _).mp
    (SUnits.fg (rankField n) (SUnits.primesOver_finite _ _ (rankConductor_pos n)))

/-- Positive proper solutions of `u₁ + ⋯ + uₙ = 1` in the rank-dependent group. -/
def rankSolutions (n : ℕ) : Set (Fin n → rankUnits n) :=
  {u | u ∈ properUnitSolutions (rankUnits n) (Fin n) ∧
    ∀ i, ∃ x : ℝ, 0 < x ∧ ((u i).val.val : ℂ) = x}

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ j : L, ‖d j‖ ^ 2

/-- Normalized squared dimensions `uᵢ = |dᵢ|² / D` for a ribbon category. -/
def modularWeight (i : L) : ℝ := ‖d i‖ ^ 2 / D

theorem modularWeight_pos (i : L) : 0 < modularWeight r i := by
  have pos (j : L) : 0 < ‖d j‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (ribbonSimpleDimension_ne_zero r j)) _
  exact div_pos (pos i) (Finset.sum_pos (fun j _ => pos j) ⟨i,Finset.mem_univ _⟩)

theorem modularWeight_sum : ∑ i : L, modularWeight r i = 1 := by
  have pos : 0 < D := (div_pos_iff_of_pos_left
    (pow_pos (norm_pos_iff.mpr (ribbonSimpleDimension_ne_zero r (fusionUnitClass ℂ))) 2)).mp
    (modularWeight_pos r (fusionUnitClass ℂ))
  unfold modularWeight
  rw [← Finset.sum_div,div_self pos.ne']

theorem ribbonDimension_norm_sq (i : L) : ((‖d i‖ ^ 2 : ℝ) : ℂ) = d i ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,ribbonSimpleDimension_real r i,sq]

variable (hm : r.IsModular ℂ) {n : ℕ}

include hm in
/-- The level controls the dimension field and the primes that may occur
in denominators of the inverse global dimension. -/
theorem modular_arithmetic_of_twistLevel_dvd (level : ribbonTwistLevel r ∣ n) :
    (∀ i, d i ∈ indicatorValueField ℂ n) ∧
      (∑ i : L, d i ^ 2)⁻¹ ∈ integralAway n := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let hs := r.isSpherical
  let u := ribbonCenterOfSpherical ℂ p hs
  have hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  have period : frobeniusSchurExponent p hs ∣ n := by
    have eq : frobeniusSchurExponent p hs = ribbonTwistLevel r :=
      braidedPairTwistLevel r p (fun _ => rfl) (hopfLinkCharacter_injective_of_isModular r hm) u hu hs
    rwa [eq]
  constructor
  · intro i
    exact pivotalDimension_mem_twistLevelField p hs u hu
      ((ribbonTwistLevel_dvd_iff u _).mp period) i.rep
  · change (sphericalDimensionInteger p : ℂ)⁻¹ ∈ integralAway n
    apply inv_mem_integralAway_of_prime_support (sphericalGlobalDimension_ne_zero p hs)
    intro P hP h
    have hn := (categoricalCauchy p hs P).mp h
    obtain ⟨q,hq⟩ := period
    rw [hq,Nat.cast_mul]
    exact P.mul_mem_right _ hn

include hm in
/-- The rank bounds the dimension field and the denominator support of `D⁻¹`. -/
theorem modular_rank_arithmetic (e : Fin n ≃ L) :
    (∀ i, d i ∈ rankField n) ∧ ((D : ℝ) : ℂ)⁻¹ ∈ integralAway (rankConductor n) := by
  have level := ribbonTwistLevel_dvd_rankBound r hm
  rw [← Fintype.card_congr e,Fintype.card_fin] at level
  simp only [Complex.ofReal_sum,ribbonDimension_norm_sq]
  exact modular_arithmetic_of_twistLevel_dvd r hm level

include hm in
/-- Every complex modular category gives a proper `S`-unit solution in the same
number field with the same prime support at a given rank. -/
theorem modular_rank_solution (e : Fin n ≃ L) :
    ∃ u ∈ rankSolutions n, ∀ i, ((u i).val.val : ℂ) = modularWeight r (e i) := by
  obtain ⟨field,den⟩ := modular_rank_arithmetic r hm e
  suffices h : ∃ u ∈ properUnitSolutions (rankUnits n) (Fin n),
      ∀ i, ((u i).val.val : ℂ) = modularWeight r (e i) by
    obtain ⟨u,hu,eq⟩ := h
    exact ⟨u,⟨hu,fun i => ⟨_,modularWeight_pos r (e i),eq i⟩⟩,eq⟩
  apply SUnits.of_positive_row (rankField n) (rankConductor n) (fun i => modularWeight r (e i))
  · exact fun i => modularWeight_pos r _
  · rw [Equiv.sum_comp,modularWeight_sum]
  · intro i
    simp only [modularWeight,Complex.ofReal_div,Complex.ofReal_sum,ribbonDimension_norm_sq]
    exact (rankField n).div_mem ((rankField n).pow_mem (field _) 2)
      ((rankField n).sum_mem fun j _ => (rankField n).pow_mem (field j) 2)
  · intro i
    rw [modularWeight, Complex.ofReal_div, ribbonDimension_norm_sq, div_eq_mul_inv]
    exact (integralAway _).mul_mem (mem_integralAway _ ((pivotalDimension_isIntegral ℂ _ _).pow 2)) den
  · intro i
    rw [← Complex.ofReal_inv,modularWeight,inv_div]
    exact mem_integralAway _ (modular_codegree_isIntegral r hm _)

include hm in
/-- The Perron row has `uᵢ⁻¹ = FPdim(C)`, without pseudo-unitarity assumptions. -/
theorem exists_modularWeight_inv_eq_globalFPDim :
    ∃ i : L, (modularWeight r i)⁻¹ = fusionGlobalFPDim (C := C) ℂ := by
  obtain ⟨i,h⟩ := characters_exhaustive (simpleBasis (C := C) ℂ) (hopfLinkCharacter r)
    (hopfLinkCharacter_injective_of_isModular r hm) rfl
    (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
  refine ⟨i,Complex.ofReal_injective ?_⟩
  rw [modularWeight,inv_div,modular_codegree r hm,
    fusionGlobalFPDim_numbering ℂ (Equiv.refl L),Complex.ofReal_sum]
  have ofReal (a : ℝ) : Complex.ofRealHom a = (a : ℂ) := rfl
  simp only [h,RingHom.comp_apply,ofReal,fusionFPCharacter_of,
    Complex.conj_ofReal,Equiv.refl_apply,sq,Complex.ofReal_mul]

/-- For a prescribed row `u`, one entry is `1 / FPdim(C)`. Taking the
union over the unknown Perron label gives a finite set of fusion tables. -/
def rankTableCandidates (u : Fin n → rankUnits n) : Set (FusionTable n) :=
  ⋃ i : Fin n, boundedFusionTables n ⌈‖((u i).val.val : ℂ)‖⁻¹⌉₊

theorem rankTableCandidates_finite (u : Fin n → rankUnits n) :
    (rankTableCandidates u).Finite :=
  Set.finite_iUnion fun _ => boundedFusionTables_finite _ _

include hm in
/-- Each labeling of any modular category of rank `n` admits a proper unit
solution whose finite set of tables contains its entire fusion rule. -/
theorem modular_table_rank_solution (e : Fin n ≃ L) :
    ∃ u ∈ rankSolutions n, (∀ i, ((u i).val.val : ℂ) = modularWeight r (e i)) ∧
      categoryTable ℂ e ∈ rankTableCandidates u := by
  obtain ⟨u,hu,eq⟩ := modular_rank_solution r hm e
  obtain ⟨j,hj⟩ := exists_modularWeight_inv_eq_globalFPDim r hm
  obtain ⟨i,rfl⟩ := e.surjective j
  refine ⟨u,hu,eq,Set.mem_iUnion.mpr ⟨i,categoryTable_mem_bounded ℂ e ?_⟩⟩
  rw [eq,Complex.norm_real,Real.norm_of_nonneg (modularWeight_pos r _).le,← hj]
  exact Nat.le_ceil _

/-- A finite list of rows gives a finite search for the full fusion tables. -/
theorem finite_tables_of_finite_rows {U : Set (Fin n → rankUnits n)} (hU : U.Finite) :
    (⋃ u ∈ U, rankTableCandidates u).Finite :=
  hU.biUnion fun _ _ => rankTableCandidates_finite _

end CatLib
