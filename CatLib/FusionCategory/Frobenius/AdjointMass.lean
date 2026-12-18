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

omit hu in
theorem transport_mass (a : ι) (U V : Set ι)
    (pairs : ∀ i j, B.Occurs a i j → (i ∈ U ↔ j ∈ V)) :
    mass d U = mass d V := by
  have split (i j : ι) :
      (if i ∈ U then M a i j * d j * d i else 0) =
      (if j ∈ V then M a i j * d i * d j else 0) := by
    by_cases z : M a i j = 0
    · simp [z]
    have e : i ∈ U ↔ j ∈ V := pairs i j (w.support a i j z)
    rw [e,mul_right_comm]
  apply mul_left_cancel₀ (w.nonzero a)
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

theorem equal_mass (cl : B.IsClosedSupport S) {x y : ι} (h : y ∈ orbit B S x) :
    mass d (orbit B (B.adjointSupport S) x) = mass d (orbit B (B.adjointSupport S) y) := by
  obtain ⟨a,ha,xy⟩ := h
  exact transport_mass w a _ _ fun _ _ => translate B hu cl ha xy

omit hu in
/-- The orbit of x has the mass of S whenever S contains x times its dual.
Left multiplication by the dual of x transports S to the dual orbit. -/
theorem local_mass (dual : ∀ i, d (B.dual i) = d i) (cl : B.IsClosedSupport S) (x : ι)
    (contains : ∀ a, B.Occurs x (B.dual x) a → a ∈ S) :
    mass d S = mass d (orbit B S x) := by
  let V := {j | B.dual j ∈ orbit B S x}
  have h : mass d S = mass d V := by
    apply transport_mass w (B.dual x)
    intro i j ij
    have e := (B.occurs_dual _ _ _).mpr ij
    rw [B.dual_involutive] at e
    constructor
    · exact fun hi => ⟨_,cl.dual hi,e⟩
    rintro ⟨a,ha,ea⟩
    have r := (B.occurs_right_dual _ _ _).mp e
    obtain ⟨b,hb,h⟩ := (B.occurs_assoc a x (B.dual x) (B.dual i)).mp ⟨_,ea,r⟩
    simpa only [B.dual_involutive i] using cl.dual (cl.mul ha (contains b hb) h)
  rw [h]
  refine sum_equiv B.dual_involutive.toPerm ?_ ?_
  · intro i
    simp [V]
  · intro i _
    exact congrArg (· ^ 2) (dual i).symm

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
