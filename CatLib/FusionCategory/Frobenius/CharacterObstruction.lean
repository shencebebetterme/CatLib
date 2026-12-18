/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:33:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointField
public import CatLib.FusionCategory.Frobenius.SixOrbit

/-! # Orbit size and divisibility restrictions on the two Galois cases -/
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
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x : SimpleClass C}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "e₀" => fusionUnitClass (C := C) ℂ
variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ}
variable {i : SimpleClass C}

local notation "f" => Perron.f
local notation "G" => Nat.card (fusionUniversalGradingGroup ℂ C)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

theorem orbit_card_bound (n m : ℕ)
    (large : ∀ x : I, m ≤ (univ.filter (· ∈ piece C n x)).card) :
    m * orbitCount C n ≤ Fintype.card I := by
  let S := piece C n
  let A := univ.image S
  have maps : (↑(univ : Finset I) : Set I).MapsTo S A := fun _ hi => mem_image_of_mem _ hi
  change m * A.card ≤ Fintype.card I
  rw [← card_univ,card_eq_sum_card_fiberwise maps,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  simp only [S,piece_eq_iff]
  exact large u

include hs in
theorem summed_degree (no : ¬ GlobalConjugacy C) (n : ℕ) :
    (degree (T n) + finrank ℚ (fpField C n)) * orbitCount C n ≤ Fintype.card I := by
  apply orbit_card_bound
  intro u
  rw [← stage_eq p hs n u]
  exact ((dichotomy p hs).resolve_left no) n u

include hs in
theorem twelve_on_orbit (no : ¬ GlobalConjugacy C)
    (span : ∀ n x, 6 ≤ finrank ℚ (orbitSpan (C := C) n x)) (n : ℕ) (x : I) :
    12 ≤ (univ.filter (· ∈ piece C n x)).card := by
  have six := span 1 (e₀)
  rw [stage_eq p hs] at six
  exact (Nat.add_le_add (span n x) (six.trans (adjoint_degree_le p hs 0 n))).trans
    (((dichotomy p hs).resolve_left no) n x)

include hs in
theorem twenty_four (no : ¬ GlobalConjugacy C)
    (two : G = 2) (span : ∀ n x, 6 ≤ finrank ℚ (orbitSpan (C := C) n x)) :
    24 ≤ Fintype.card I := by
  obtain ⟨n,stable⟩ := exists_stable C
  have le := grading_le_orbits stable
  rw [two] at le
  exact (Nat.mul_le_mul_left 12 le).trans (orbit_card_bound n 12 (twelve_on_orbit p hs no span n))

def fpIdeal (V : Set I) : Submodule ℤ ℝ :=
  Submodule.span ℤ {z | ∃ i ∉ V, ∃ j : I, z = f i * f j}

omit [Fintype (SimpleClass C)] in
theorem fp_in (miss : i ∉ V) : f i ∈ fpIdeal V := by
  apply Submodule.subset_span
  refine ⟨i,miss,e₀,?_⟩
  rw [Perron.f,Perron.f,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,mul_one]

theorem fp_pull (σ : ℂ ≃ₐ[ℚ] ℂ) (eq : ∀ i : I, σ (d i ^ 2) = (f i : ℂ)^2)
    (k : ReductionKernel s V Q) {z : ℝ} (mem : z ∈ fpIdeal V) :
    σ.symm (z : ℂ) ∈ Q := by
  have sign (i : I) : σ.symm (f i : ℂ) = d i ∨ σ.symm (f i : ℂ) = - d i := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,← eq,σ.symm_apply_apply]
  unfold fpIdeal at mem
  induction mem using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,miss,j,rfl⟩ := h
    have prod := k.mul j _ (k.killed miss)
    rw [Complex.ofReal_mul,map_mul,mul_comm]
    rcases sign j with hj|hj <;> rcases sign i with hi|hi <;>
      simpa only [hj,hi,neg_mul,mul_neg,neg_neg,Submodule.neg_mem_iff] using prod
  | zero => simp
  | add _ _ _ _ hu hv => rw [Complex.ofReal_add,map_add]; exact Q.add_mem hu hv
  | smul m _ _ hu =>
    simpa only [zsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast,map_mul,map_intCast]
      using Q.smul_mem m hu

theorem fp_excluded (conj : GlobalConjugacy C) (k : ReductionKernel s V Q)
    {z : ℝ} (mem : z ∈ fpIdeal V) (nz : z ≠ 0) : ¬ IsIntegral ℤ ((D) / z) := by
  obtain ⟨σ,eq⟩ := conj
  have dim := global_dimension σ eq s
  intro int
  apply k.exclude _ (fp_pull σ eq k mem) ((map_ne_zero σ.symm).mpr (Complex.ofReal_ne_zero.mpr nz))
  have h : IsIntegral ℤ (σ.symm (((D) / z : ℝ) : ℂ)) :=
    (int.map Complex.ofRealHom.toIntAlgHom).map σ.symm.toRingEquiv.toRingHom.toIntAlgHom
  rwa [Complex.ofReal_div,← dim,map_div₀,σ.symm_apply_apply] at h

def PerronObstruction (V : Set I) : Prop :=
  (GlobalConjugacy C ∧
    (∀ z ∈ fpIdeal V, z ≠ 0 → ¬ IsIntegral ℤ ((D) / z)) ∧
    ∀ i ∉ V, ¬ IsIntegral ℤ ((D) / f i) ∧
      ∀ n, ¬ IsIntegral ℤ (mass f (T n) ^ 2 / Perron.partialDimension (T n) i i)) ∨
  (¬ GlobalConjugacy C ∧ LargeOrbits C ∧ 24 ≤ Fintype.card I ∧
    (∀ n x, 12 ≤ (univ.filter (· ∈ piece C n x)).card) ∧
    ∀ n, (degree (T n) + finrank ℚ (fpField C n)) * orbitCount C n ≤ Fintype.card I)

include hs in
theorem perron_obstruction (k : ReductionKernel s V Q)
    (two : G = 2) (span : ∀ n x, 6 ≤ finrank ℚ (orbitSpan (C := C) n x)) :
    PerronObstruction V := by
  by_cases yes : GlobalConjugacy C
  · refine Or.inl ⟨yes,fun _ h nz => fp_excluded yes k h nz,fun i hi =>
      ⟨fp_excluded yes k (fp_in hi) (Perron.pos i).ne',fun n test => ?_⟩⟩
    obtain ⟨σ,eq⟩ := yes
    exact k.miss hi (Perron.of_partial_dimension n σ.toRingEquiv (fun a _ => eq a) s i test)
  exact Or.inr ⟨yes,(dichotomy p hs).resolve_left yes,twenty_four p hs yes two span,
    twelve_on_orbit p hs yes span,
    summed_degree p hs yes⟩

end OrbitDegree
end CatLib.Frobenius.Tower
