/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:51:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointDivisibility

/-! # Integral ratios by elimination in the signed fusion table

An unknown set consists of the labels whose dimensions, divided by a
fixed simple dimension, have yet to be proved integral. A product with
known input and only one unknown output of multiplicity one eliminates
that output.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory FusionCenter IntrinsicSphericalization BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => simpleDimension C

theorem dim_integral (i : SimpleClass C) : IsIntegral ℤ (d i) := by
  have h : pivotalDimension ℂ (coverPivotal C) (positive C i) = d i :=
    coverPivotal_dimension C (positive C i)
  exact h ▸ pivotalDimension_isIntegral ℂ (coverPivotal C) (positive C i)

/-- A cut is crossed by one signed fusion row with coefficient ±1. -/
def Crosses (V : Set (SimpleClass C)) : Prop :=
  ∃ a i y : SimpleClass C, i ∉ V ∧ y ∈ V ∧
    (signedCoefficient C a i y = 1 ∨ signedCoefficient C a i y = -1) ∧
    ∀ j ∈ V, j ≠ y → signedCoefficient C a i j = 0

/-- The unsigned criterion is checked directly on multiplicities. -/
theorem crosses_of_one {V : Set (SimpleClass C)} {a i y : SimpleClass C}
    (hi : i ∉ V) (hy : y ∈ V) (one : (B).coeff a i y = 1)
    (uniq : ∀ j ∈ V, (B).Occurs a i j → j = y) : Crosses C V := by
  refine ⟨a,i,y,hi,hy,?_,?_⟩
  · have h := signMultiplicity_add C a i y
    change (fusionClassBasis ℂ).repr (fusionClassBasis ℂ a * fusionClassBasis ℂ i) y = 1 at one
    rw [fusionClassBasis_mul_coeff] at one
    unfold signedCoefficient
    omega
  intro j hj ne
  by_contra nz
  exact ne (uniq j hj ((signed_weights C).support a i j (by exact_mod_cast nz)))

def bad (x : SimpleClass C) := {y : SimpleClass C | ¬ IsIntegral ℤ (d y / d x)}

theorem no_crossing (x : SimpleClass C) : ¬ Crosses C (bad C x) := by
  rintro ⟨a,i,y,hi,hy,one,uniq⟩
  have good : IsIntegral ℤ (d i / d x) := not_not.mp hi
  let term (j : SimpleClass C) := (signedCoefficient C a i j : ℂ) * (d j / d x)
  have all : IsIntegral ℤ (∑ j, term j) := by
    simp only [term,← mul_div_assoc,← Finset.sum_div,← simpleDimension_product]
    rw [mul_div_assoc]
    exact (dim_integral C a).mul good
  have rest : IsIntegral ℤ (∑ j ∈ Finset.univ.erase y, term j) := by
    apply IsIntegral.sum
    intro j hj
    by_cases g : IsIntegral ℤ (d j / d x)
    · exact (isIntegral_intCast _).mul g
    rw [show term j = 0 by simp [term,uniq j g (Finset.mem_erase.mp hj).1]]
    exact isIntegral_zero
  have main := all.sub rest
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ y),sub_sub_cancel] at main
  apply hy
  rcases one with h | h
  · simpa [term,h] using main
  · simpa [term,h] using main.neg

/-- Closure is purely combinatorial. It may use rows outside the acting subring. -/
def Reachable (x y : SimpleClass C) : Prop :=
  ∀ V, x ∉ V → y ∈ V → Crosses C V

theorem ratio (x y : SimpleClass C) (r : Reachable C x y) :
    IsIntegral ℤ (d y / d x) := by
  by_contra h
  apply no_crossing C x
  refine r _ (fun hx => hx ?_) h
  rw [div_self ((signed_weights C).nonzero x)]
  exact isIntegral_one

theorem mass_ratio (U : Set (SimpleClass C)) (x : SimpleClass C)
    (r : ∀ y ∈ U, Reachable C x y) : IsIntegral ℤ (mass d U / d x ^ 2) := by
  rw [mass,Finset.sum_div]
  apply IsIntegral.sum
  intro y hy
  rw [← div_pow]
  exact (ratio C x y (r y (Finset.mem_filter.mp hy).2)).pow 2

theorem orbit_quotient (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (n : ℕ) (x : SimpleClass C) (r : ∀ y ∈ piece C n x, Reachable C x y) :
    IsIntegral ℤ (weight C n (fusionUnitClass ℂ) * weight C n x / squaredNormOfIso ℂ (s x)) := by
  rw [norm_eq C s,mul_div_assoc]
  have hu : IsIntegral ℤ (weight C n (fusionUnitClass ℂ)) :=
    IsIntegral.sum _ fun i _ => (dim_integral C i).pow 2
  exact hu.mul (mass_ratio C _ x r)

theorem global_ratio (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (n : ℕ) (x : SimpleClass C) (r : ∀ y ∈ piece C n x, Reachable C x y) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ (s x)) := by
  obtain ⟨k,e⟩ := global_eq C s n x
  rw [e,norm_eq C s,mul_div_assoc]
  exact (isIntegral_natCast k).mul (mass_ratio C _ x r)

end CatLib.Frobenius.Tower
