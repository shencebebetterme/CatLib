/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:34:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointOrbit
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

/-! # Equal masses along the upper central series

The transition matrices are allowed to be signed. Their support only
has to be contained in the original fusion rules.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open scoped Classical
open Finset
variable {ι A K : Type*} [Ring A] [Fintype ι] [Field K] (B : BasedRingData ι A)
    {S : Set ι} (d : ι → K)

/-- The two eigenvector equations use the same eigenvalue. -/
structure Weights (M : ι → ι → ι → K) : Prop where
  nonzero : ∀ a, d a ≠ 0
  support : ∀ a i j, M a i j ≠ 0 → B.Occurs a i j
  row : ∀ a i, ∑ j, M a i j * d j = d a * d i
  col : ∀ a j, ∑ i, M a i j * d i = d a * d j

def mass (U : Set ι) := ∑ i ∈ univ.filter (· ∈ U), d i ^ 2

variable {B d} {M : ι → ι → ι → K} (w : Weights B d M) (hu : B.IsUnital)
include w hu

theorem equal_mass (cl : B.IsClosedSupport S) {x y : ι} (h : y ∈ orbit B S x) :
    mass d (orbit B (B.adjointSupport S) x) = mass d (orbit B (B.adjointSupport S) y) := by
  obtain ⟨a,ha,xy⟩ := h
  let U := orbit B (B.adjointSupport S) x
  let V := orbit B (B.adjointSupport S) y
  have split (i j : ι) :
      (if i ∈ U then M a i j * d j * d i else 0) =
      (if j ∈ V then M a i j * d i * d j else 0) := by
    by_cases z : M a i j = 0
    · simp [z]
    have e : i ∈ U ↔ j ∈ V := translate B hu cl ha xy (w.support a i j z)
    rw [e,mul_right_comm]
  apply mul_left_cancel₀ (w.nonzero a)
  change d a * mass d U = d a * mass d V
  simp only [mass,sum_filter,mul_sum]
  calc
    _ = ∑ i, ∑ j, if i ∈ U then M a i j * d j * d i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases m : i ∈ U
      · simp only [m,ite_true,← sum_mul,w.row]; ring
      simp [m]
    _ = ∑ j, ∑ i, if j ∈ V then M a i j * d i * d j else 0 := by
      simp_rw [split]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      by_cases m : j ∈ V
      · simp only [m,ite_true,← sum_mul,w.col]; ring
      simp [m]

/-- Refinement by the adjoint partitions an orbit into equally weighted pieces. -/
theorem refine_mass (cl : B.IsClosedSupport S) (x : ι) :
    ∃ m : ℕ, mass d (orbit B S x) = m * mass d (orbit B (B.adjointSupport S) x) := by
  let I := univ.filter (· ∈ orbit B S x)
  let f := orbit B (B.adjointSupport S)
  have maps : ∀ i ∈ I, f i ∈ I.image f := fun i hi => mem_image_of_mem f hi
  refine ⟨(I.image f).card,?_⟩
  change ∑ i ∈ I, d i ^ 2 = _ * mass d (f x)
  rw [← sum_fiberwise_of_maps_to maps,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  have yx := (mem_filter.mp hy).2
  have eq : I.filter (fun i => f i = f y) = univ.filter (· ∈ f y) := by
    ext i
    simp only [I,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨_,e⟩
      rw [← e]
      exact self_mem B hu (closed_ad B S) i
    intro h
    refine ⟨trans B cl yx ?_,orbit_eq B (closed_ad B S) h⟩
    obtain ⟨a,ha,g⟩ := h
    exact ⟨a,ad_le B cl ha,g⟩
  rw [eq]
  exact (equal_mass w hu cl yx).symm

omit w [Fintype ι] in
theorem full_orbit (x : ι) : orbit B Set.univ x = Set.univ := by
  ext i
  refine iff_of_true ?_ trivial
  obtain ⟨a,h⟩ := B.exists_product_index hu i (B.dual x)
  exact ⟨a,trivial,(B.occurs_right_dual _ _ _).mpr h⟩

/-- The full mass is an integer multiple of the mass at every stage. -/
theorem tower_mass (x : ι) (n : ℕ) :
    ∃ m : ℕ, (∑ i, d i ^ 2) = m * mass d (orbit B (B.upperCentralSeries n) x) := by
  induction n with
  | zero => exact ⟨1,by simp [BasedRingData.upperCentralSeries,full_orbit hu,mass]⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨l,g⟩ := refine_mass w hu (closed_stage B n) x
    exact ⟨k*l,by rw [h,g,Nat.cast_mul,mul_assoc]; rfl⟩

end CatLib.Frobenius.Tower
