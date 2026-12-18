/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:36:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GlobalConjugacy
public import CatLib.FusionCategory.Center.GaloisUnitAction
public import CatLib.Classification.RankFour.PerronField

/-! # The adjoint dimension field lies in the global FP field

The transfer character of a Galois conjugate of the vacuum gives
a grading when the automorphism fixes the global FP dimension. Every
positive stage is in its neutral component.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x : SimpleClass C}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)

local notation "e₀" => fusionUnitClass (C := C) ℂ
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "f" => Perron.f
open IntermediateField
open scoped IntermediateField

section
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

include hs in
theorem fixed_channels (σ : ℂ ≃+* ℂ) (fix : σ (F) = F) :
    (∀ i : I, σ (d i ^ 2) = d i ^ 2) ∧
      ∀ n, ∀ i ∈ T (n+1), σ (d i) = d i := by
  let q (i : I) := σ (pivotalDimension ℂ p i.rep) / pivotalDimension ℂ p i.rep
  have dual (i : I) : q ((B).dual i) = q i := by
    have e : pivotalDimension ℂ p (fusionDualClass ℂ i).rep = pivotalDimension ℂ p i.rep :=
      (pivotalDimension_dual_conj p i).trans (sphericalDimension_real p hs i.rep)
    change q (fusionDualClass ℂ i) = _
    simp only [q,e]
  have un : q (e₀) = 1 := by
    have e : pivotalDimension ℂ p (e₀).rep = 1 :=
      (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    simp [q,e]
  have mul (i j k : I) (occ : (B).Occurs i j k) : q k = q i * q j := by
    have nz : N i.rep j.rep k.rep ≠ 0 := Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ)
    exact InducedUnit.galois_ratio_on_channel_of_fixed_fp p hs σ fix i.rep j.rep k.rep nz
  have sqr (i : I) : q i * q i = 1 := by
    have one : (N (fusionDualClass ℂ i).rep i.rep (e₀).rep : ℤ) = 1 := by
      rw [fusionMultiplicity_unit,ite_eq_left rfl]
    have occ : (B).Occurs ((B).dual i) i (e₀) := by
      apply (Perron.occurs ..).mpr
      change (N (fusionDualClass ℂ i).rep i.rep (e₀).rep : ℝ) ≠ 0
      exact_mod_cast one.trans_ne one_ne_zero
    have eq := mul _ _ _ occ
    rwa [dual,un,eq_comm] at eq
  have nz (i : I) : pivotalDimension ℂ p i.rep ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app _)
  constructor
  · intro i
    have t := sqr i
    rw [← pow_two] at t
    unfold q at t
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero 2 (nz i)),← map_pow,
      pivotal_square p hs] at t
    exact t
  intro n i hi
  have e : q i = 1 := by
    change (B).Generated {k | ∃ j ∈ T n, (B).coeff j ((B).dual j) k ≠ 0} i at hi
    induction hi with
    | of_mem m =>
      obtain ⟨j,_,occ⟩ := m
      rw [mul _ _ _ occ,dual,sqr]
    | @unit i m =>
      have base : (B).basis (e₀) = 1 := fusionClassBasis_unit ℂ
      rw [← base] at m
      have eq : (e₀) = i := by
        by_contra ne
        exact m (by simp [Ne.symm ne])
      exact eq ▸ un
    | dual _ ih => rw [dual,ih]
    | mul _ _ m ih jh => rw [mul _ _ _ m,ih,jh,one_mul]
  unfold q at e
  rw [div_eq_one_iff_eq (nz i)] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i) with pos|neg
  · rwa [← pos]
  rwa [neg,map_neg,neg_inj] at e


end

theorem global_in_fp (n : ℕ) : (F) ∈ fpField C n := by
  let K := fpField C n
  have sum : (∑ i : I, f i ^ 2) = (orbitIndex (B) (e₀) n : ℝ) * mass f (T n) := by
    have eq := index_mass (fusionBasedRingData_isFusion (C := C) ℂ).2 Perron.fp_weights (e₀) n
    change _ = _ * mass f (piece C n (e₀)) at eq
    rwa [unit_piece] at eq
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl I)]
  change ((∑ i : I, f i ^ 2 : ℝ) : ℂ) ∈ K
  rw [sum,Complex.ofReal_mul,Complex.ofReal_natCast,mass,Complex.ofReal_sum]
  refine K.mul_mem (K.natCast_mem _) (K.sum_mem fun i hi => ?_)
  rw [Complex.ofReal_pow]
  exact K.pow_mem (IntermediateField.subset_adjoin _ _ ⟨⟨i,hi⟩,rfl⟩) 2

include hs in
theorem adjoint_field (n : ℕ) : dimField (T (n+1)) ≤ ℚ⟮(F)⟯ := by
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  have inc : ℚ⟮(F)⟯ ≤ algebraicClosure ℚ ℂ := by
    let := fp_finite (C := C) n
    refine (adjoin_simple_le_iff.mpr (global_in_fp (C := C) n)).trans ?_
    intro z hz
    exact mem_algebraicClosure_iff'.mpr
      ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨z,hz⟩ : fpField C n)).map (fpField C n).val)
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  by_contra out
  obtain ⟨σ,fix,move⟩ := RankFour.exists_aut_fixing_field_moving inc
    (mem_algebraicClosure_iff'.mpr ((dim_integral C i.val).tower_top (A := ℚ))) out
  exact move ((fixed_channels p hs σ (fix _ (mem_adjoin_simple_self ℚ _))).2 n _
    (mem_filter.mp i.property).2)

include hs in
theorem adjoint_degree_dvd (n m : ℕ) : degree (T (n+1)) ∣ finrank ℚ (fpField C m) := by
  let := fp_finite (C := C) m
  rw [← field_degree (closed_stage (B) _)]
  exact finrank_dvd_of_le_right
    ((adjoint_field p hs n).trans (adjoin_simple_le_iff.mpr (global_in_fp m)))


include hs in
theorem adjoint_degree_le (n m : ℕ) : degree (T (n+1)) ≤ finrank ℚ (fpField C m) := by
  let := fp_finite (C := C) m
  exact Nat.le_of_dvd finrank_pos (adjoint_degree_dvd p hs n m)

include hs in
theorem global_of_below_double
    (small : (univ.filter (· ∈ piece C (n+1) x)).card <
      2 * finrank ℚ (orbitSpan (n+1) x)) : GlobalConjugacy C := by
  apply global_of_short p hs (x := x) (n := n+1)
  rw [two_mul,stage_eq p hs] at small
  rw [stage_eq p hs]
  exact small.trans_le (Nat.add_le_add_left (adjoint_degree_le p hs n (n+1)) _)

include hs in
theorem iff_fp_of_below_double
    (small : (univ.filter (· ∈ piece C (n+1) x)).card <
      2 * finrank ℚ (orbitSpan (n+1) x))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (y : I) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s y)) ↔
      IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / f y) :=
  (global_of_below_double p hs small).iff_fp s y

end OrbitDegree
end CatLib.Frobenius.Tower
