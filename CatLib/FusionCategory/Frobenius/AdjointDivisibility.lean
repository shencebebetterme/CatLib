/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:38:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntrinsicOrbit
public import CatLib.FusionCategory.Frobenius.Converse

/-! # Frobenius divisibility along the upper central series

A constant squared norm on a single orbit gives an integer quotient
already for the first power of the global dimension. In a nilpotent
category, every simple eventually has a singleton orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

namespace Tower

variable (C) [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ

/-- A stage at which the series has reached its fixed point. -/
def Stable (n : ℕ) :=
  (B).upperCentralSeries (n+1) = (B).upperCentralSeries n

theorem exists_stable :
    ∃ n, Stable C n := by
  obtain ⟨S,⟨n,rfl⟩,h⟩ := exists_minimal_of_wellFoundedLT
    (fun S => S ∈ Set.range (B).upperCentralSeries) ⟨_,0,rfl⟩
  have sub : (B).upperCentralSeries (n+1) ⊆ (B).upperCentralSeries n :=
    ad_le (B) (closed_stage (B) n)
  exact ⟨n,le_antisymm sub (h ⟨n+1,rfl⟩ sub)⟩

variable {C} (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)

/-- In particular, equal norms on the orbit suffice even if there are
other orbits with nonconstant norms. -/
theorem integer_multiple {n : ℕ} (x : SimpleClass C)
    (same : ∀ y ∈ piece C n x, squaredNormOfIso ℂ (s y) = squaredNormOfIso ℂ (s x)) :
    ∃ m : ℕ, categoricalDimOfIso ℂ s = (m : ℂ) * squaredNormOfIso ℂ (s x) := by
  obtain ⟨k,h⟩ := global_eq C s n x
  let U := Finset.univ.filter (· ∈ piece C n x)
  have e : weight C n x = (U.card : ℂ) * squaredNormOfIso ℂ (s x) := by
    calc
      _ = ∑ _i ∈ U, squaredNormOfIso ℂ (s x) := by
        apply Finset.sum_congr (s₁ := U) rfl
        intro i hi
        exact (norm_eq C s i).symm.trans (same i (Finset.mem_filter.mp hi).2)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  exact ⟨k * U.card,by rw [h,e,Nat.cast_mul,mul_assoc]⟩

/-- The remaining arithmetic test involves only two orbits at the same
stage, one through the unit and one through the given simple. -/
theorem of_two_orbits {n : ℕ} (x : SimpleClass C)
    (h : IsIntegral ℤ (weight C n (fusionUnitClass ℂ) * weight C n x / squaredNormOfIso ℂ (s x))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨k,hk⟩ := global_eq C s n (fusionUnitClass ℂ)
  obtain ⟨l,hl⟩ := global_eq C s n x
  have e : categoricalDimOfIso ℂ s ^ 2 =
      (k : ℂ) * l * (weight C n (fusionUnitClass ℂ) * weight C n x) := by
    rw [mul_mul_mul_comm,← hk,← hl,sq]
  rw [e,mul_div_assoc]
  exact ((isIntegral_natCast k).mul (isIntegral_natCast l)).mul h

theorem of_multiple {z : ℂ} (h : ∃ m : ℕ, categoricalDimOfIso ℂ s = (m : ℂ) * z) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / z) := by
  obtain ⟨m,hm⟩ := h
  by_cases hz : z = 0
  · rw [hz,div_zero]
    exact isIntegral_zero
  rw [sq,mul_div_assoc,show categoricalDimOfIso ℂ s / z = (m : ℂ) by
    rw [hm,mul_div_cancel_right₀ _ hz]]
  exact (intrinsicDimension_isIntegral s).mul (isIntegral_natCast m)

end Tower

open Tower

/-- Reduction to nonconstant orbits for the terminal adjoint subcategory.
The test uses the product of the two orbit masses, without their indices. -/
theorem divisibility_of_stable_orbits [Fintype (SimpleClass C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (test : ∀ n, Stable C n → ∀ x : SimpleClass C,
      (∃ y ∈ piece C n x, squaredNormOfIso ℂ (s y) ≠ squaredNormOfIso ℂ (s x)) →
      IsIntegral ℤ (weight C n (fusionUnitClass ℂ) * weight C n x / squaredNormOfIso ℂ (s x))) :
    Divisibility C := by
  intro t X _ u
  let x := SimpleClass.of X
  rw [categoricalDimOfIso_independent ℂ t s, ← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  obtain ⟨n,hn⟩ := exists_stable C
  by_cases h : ∃ y ∈ piece C n x, squaredNormOfIso ℂ (s y) ≠ squaredNormOfIso ℂ (s x)
  · exact of_two_orbits s x (test n hn x h)
  exact of_multiple s (integer_multiple s (n := n) x fun y hy => by
    by_contra ne
    exact h ⟨y,hy,ne⟩)

/-- For a nilpotent category, each intrinsic squared norm divides the global
dimension with a natural number quotient. -/
theorem global_multiple_of_nilpotent (nil : IsNilpotentFusion C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) :
    ∃ m : ℕ, categoricalDimOfIso ℂ s = (m : ℂ) * squaredNormOfIso ℂ u := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨_,n,e⟩ := (isNilpotentFusion_iff_basedRing ℂ C).mp nil
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s (SimpleClass.of X)) u]
  apply integer_multiple s (n := n)
  intro y hy
  rw [piece,e] at hy
  obtain ⟨a,ha,g⟩ := hy
  have eq := ((fusionBasedRingData (C := C) ℂ).occurs_unit_left ha _ _).mp g
  rw [eq]

/-- Theorem 1.1 without any geometric input for nilpotent fusion categories. -/
theorem divisibility_of_nilpotent (nil : IsNilpotentFusion C) : Divisibility C := by
  intro s X _ u
  let := SimpleClass.fintype ℂ C
  exact of_multiple s (global_multiple_of_nilpotent nil s X u)

/-- In fact the diagonal estimate holds for every object. -/
theorem boundedDiagonal_of_nilpotent [Fintype (SimpleClass C)] (nil : IsNilpotentFusion C)
    (p : PivotalStructure C) (hs : p.IsSpherical) (V : C) :
    BoundedDiagonal p V (sumSquares p) :=
  boundedDiagonal_of_sphericalDivisibility p
    ((divisibility_iff_spherical p hs).mp (divisibility_of_nilpotent nil)) V

end CatLib.Frobenius
