/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:15:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitEigenline
public import CatLib.FusionCategory.Frobenius.IntrinsicGeneration
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Signed minors with two independently chosen orbit indices

The numerator D² provides two factors. Use the sum of squares on one
orbit, and take the other index from any stage and any orbit. The
individual coordinates can be eliminated by unrelated minors. One prime
has to obstruct all the resulting certificates.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

local notation "M" => signedCoefficient C
local notation "k" => orbitIndex (B)

namespace SignedElimination

local notation "H" => relativeMass (B) (And.right (fusionBasedRingData_isFusion (C := C) ℂ))
local notation "T" => BasedRingData.upperCentralSeries (B)

def entry (n : ℕ) (i j a : I) : ℤ := if a ∈ T n then M a i j else 0

def block (n : ℕ) (r s : I → ℤ) : I → ℤ :=
  ∑ i, ∑ j, (r i * s j) • entry n i j

def Factors (r s t : I → ℤ) : Prop :=
  ∃ (n : ℕ) (y : I) (m : ℕ) (z : I) (j : ℕ),
    (∀ i, r i ≠ 0 → i ∈ piece C n y) ∧ (∀ i, s i ≠ 0 → i ∈ piece C n y) ∧
      block n r s = (m : ℤ) • t ∧ H y n * m ∣ k z j

theorem evaluate_entry {n : ℕ} {i j : I} (hj : j ∈ piece C n i) :
    d i * d j = (H i n : ℂ) * evaluate C (entry n i j) := by
  rw [orbit_product hj]
  simp [evaluate,entry,sum_filter,ite_mul]

theorem evaluate_block {n : ℕ} {y : I} {r s : I → ℤ}
    (hr : ∀ i, r i ≠ 0 → i ∈ piece C n y) (hs : ∀ i, s i ≠ 0 → i ∈ piece C n y) :
    evaluate C r * evaluate C s = (H y n : ℂ) * evaluate C (block n r s) := by
  change (∑ i, (r i : ℂ) * d i) * (∑ j, (s j : ℂ) * d j) = _
  rw [sum_mul]
  simp only [block,map_sum,map_smul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases ri : r i = 0
  · simp [ri]
  by_cases sj : s j = 0
  · simp [sj]
  have eq := (piece_eq_iff n i y).mpr (hr i ri)
  have same : (H i n : ℂ) = H y n := by
    apply mul_right_cancel₀ (mass_stage_ne_zero (C := C) n)
    rw [← weight_relative,← weight_relative,weight,weight,eq]
  have val := evaluate_entry (show j ∈ piece C n i by rw [eq]; exact hs j sj)
  rw [same] at val
  rw [zsmul_eq_mul,Int.cast_mul]
  linear_combination (r i : ℂ) * s j * val

theorem Factors.equation {r s t : I → ℤ} (fac : Factors r s t) :
    ∃ (z : I) (j b : ℕ), evaluate C t * k z j = (b : ℂ) * (evaluate C r * evaluate C s) := by
  obtain ⟨n,y,m,z,j,hr,hs,prod,b,hb⟩ := fac
  refine ⟨z,j,b,?_⟩
  rw [evaluate_block hr hs,prod,map_smul,zsmul_eq_mul,Int.cast_natCast,hb]
  simp only [Nat.cast_mul]
  ring

/-- Close the signed relations under multiplication by simple objects
and include the identity of projected traces on arbitrary orbits. -/
inductive Row (V : Set I) : (I → ℤ) → Prop
  | compress {r n F} (x : I) (hr : Row V r) (hf : Cross.Intertwiner n F)
      (supp : ∀ j, r j ≠ 0 → j ∈ piece C n x) : Row V (Cross.compress n x F r)
  | cancel {r s t} (hr : Row V r) (hs : Row V s) (fac : Factors r s t) : Row V t
  | pair {n : ℕ} {x y a : I} {m : ℤ} (hx : x ∉ V) (ne : x ≠ y)
      (orbit : piece C n x = {x,y}) (ha : a ∈ T n) (mix : M a x y ≠ 0)
      (clear : M a x y ∣ m * (M a y y - M a x x)) : Row V (m • Pi.single y 1)
  | base {r} (hr : r ∈ relations C V) : Row V r
  | trace (S : ClosedSimpleClasses ℂ C) (y : I) :
      Row V (projectedTrace S y - traceVector C {i | S.mem i})
  | add {r t} (hr : Row V r) (ht : Row V t) : Row V (r + t)
  | smul (m : ℤ) {r} (hr : Row V r) : Row V (m • r)
  | left (a : I) {r} (hr : Row V r) : Row V (∑ i, r i • M a i)
  | right (a : I) {r} (hr : Row V r) : Row V (∑ i, r i • M i a)

variable {V : Set (SimpleClass C)}

theorem evaluate_left (a : I) (r : I → ℤ) :
    evaluate C (∑ i, r i • M a i) = d a * evaluate C r := by
  simp only [map_sum,map_smul,evaluate_product]
  simp only [zsmul_eq_mul]
  simp_rw [mul_left_comm _ (d a)]
  rw [← mul_sum]
  rfl

theorem evaluate_right (a : I) (r : I → ℤ) :
    evaluate C (∑ i, r i • M i a) = d a * evaluate C r := by
  simp only [map_sum,map_smul,evaluate_product]
  simp only [zsmul_eq_mul,← mul_assoc,← sum_mul]
  rw [mul_comm]
  rfl

theorem Row.restrict {W : Set I} (sub : W ⊆ V) {r : I → ℤ} (hr : Row V r) : Row W r := by
  induction hr with
  | base h =>
    apply Row.base
    refine Submodule.span_mono ?_ h
    rintro r (⟨i,hi,rfl⟩|⟨i,hi,a,rfl⟩|rest)
    · exact Or.inl ⟨i,fun h => hi (sub h),rfl⟩
    · exact Or.inr (Or.inl ⟨i,fun h => hi (sub h),a,rfl⟩)
    · exact Or.inr (Or.inr rest)
  | pair h ne o ha mix clear => exact .pair (fun e => h (sub e)) ne o ha mix clear
  | trace S y => exact .trace S y
  | add _ _ a b => exact .add a b
  | smul m _ a => exact .smul m a
  | left a _ h => exact .left a h
  | right a _ h => exact .right a h
  | compress x _ hf supp ih => exact .compress x ih hf supp
  | cancel _ _ f a b => exact .cancel a b f

theorem Row.missing {i : I} (hi : i ∉ V) : Row V (Pi.single i 1) :=
  .base (Submodule.subset_span (Or.inl ⟨i,hi,rfl⟩))

theorem Row.entry_missing {n : ℕ} {i j : I} (hi : i ∉ V) (hj : j ∉ V)
    (same : j ∈ piece C n i) : Row V (entry n i j) := by
  refine .cancel (.missing hi) (.missing hj) ⟨n,i,1,fusionUnitClass ℂ,n,?_,?_,?_,?_⟩
  · intro a ha
    by_cases e : a = i
    · subst a; exact (piece_eq_iff n i i).mp rfl
    simp [e] at ha
  · intro a ha
    by_cases e : a = j
    · exact e.symm ▸ same
    simp [e] at ha
  · simp [block,Pi.single_apply,mul_ite,ite_smul]
  · rw [stage_index i n,mul_one]
    exact dvd_mul_left _ _

theorem Row.sum {ι : Type*} (S : Finset ι) (r : ι → I → ℤ)
    (hr : ∀ i ∈ S, Row V (r i)) : Row V (∑ i ∈ S, r i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact .base (Submodule.zero_mem _)
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact .add (hr i (mem_insert_self ..)) (ih fun j hj => hr j (mem_insert_of_mem hj))

theorem Row.isolate {r : I → ℤ} (hr : Row V r)
    {y : I} (uniq : ∀ j ∈ V, j ≠ y → r j = 0) : Row V (r y • Pi.single y 1) := by
  have rest : Row V (∑ i ∈ univ.erase y, (-r i) • Pi.single i 1) := by
    apply Row.sum
    intro i hi
    by_cases vi : i ∈ V
    · rw [uniq i vi (mem_erase.mp hi).1,neg_zero,zero_smul]
      exact .base (Submodule.zero_mem _)
    exact .smul _ (.base (Submodule.subset_span (Or.inl ⟨i,vi,rfl⟩)))
  have eq : r y • Pi.single y 1 = r + ∑ i ∈ univ.erase y, (-r i) • Pi.single i 1 := by
    ext j
    by_cases e : j = y
    · subst j
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    simp [Finset.sum_apply,Pi.single_apply,mul_ite,e]
  rw [eq]
  exact hr.add rest

theorem minor {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → I) (r : ι → I → ℤ)
    (hr : ∀ i, Row V (r i)) (support : ∀ i j, j ∈ V → r i j ≠ 0 → j ∈ Set.range e)
    (b : ι) : Row V ((Matrix.of (fun i j => r i (e j))).det • Pi.single (e b) 1) := by
  let A := Matrix.of (fun i j => r i (e j))
  let z : I → ℤ := ∑ i, A.adjugate b i • r i
  have hz : Row V z := Row.sum _ _ fun i _ => (hr i).smul _
  have val (j : ι) : z (e j) = if b = j then A.det else 0 := by
    have eq := congrArg (fun m : Matrix ι ι ℤ => m b j) (Matrix.adjugate_mul A)
    simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero] at eq
    simpa only [z,A,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq
  have uniq (j : I) (hj : j ∈ V) (ne : j ≠ e b) : z j = 0 := by
    by_cases m : j ∈ Set.range e
    · obtain ⟨c,rfl⟩ := m
      exact (val c).trans (ite_eq_right (fun eq => ne (congrArg e eq.symm)))
    rw [show z = ∑ i, A.adjugate b i • r i from rfl,Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    have zero : r i j = 0 := Classical.byContradiction fun h => m (support i j hj h)
    rw [Pi.smul_apply,zero,smul_zero]
  have rel := hz.isolate uniq
  rwa [val,ite_eq_left rfl] at rel

def Certificate (V : Set I) (t : ℤ) : Prop :=
  ∃ (n r : ℕ) (y z : I), ∀ i ∈ piece C n y ∩ V,
    ∃ m : ℤ, m ^ 2 ∣ t * k y n * k z r ∧ Row V (m • Pi.single i 1)

theorem Certificate.restrict {W : Set I} (sub : W ⊆ V) {t : ℤ}
    (cert : Certificate V t) : Certificate W t := by
  obtain ⟨n,r,y,z,cover⟩ := cert
  refine ⟨n,r,y,z,fun i hi => ?_⟩
  obtain ⟨m,div,rel⟩ := cover i ⟨hi.1,sub hi.2⟩
  exact ⟨m,div,rel.restrict sub⟩

end SignedElimination
end CatLib.Frobenius.Tower
