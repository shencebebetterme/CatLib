/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:58:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitTriples
public import CatLib.FusionCategory.Frobenius.OrbitMinors

/-! # Separating fusion columns by an orbit projector

An irrational ratio of squared norms prevents proportional
multiplicity columns. Every row meeting one of the two columns
extends to a nonzero minor, even for an orbit of a proper subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)

def minorTwo (a b x y z : I) : ℤ :=
  product a x y * product b x z - product a x z * product b x y

include hs

theorem projector_factor (S : ClosedSimpleClasses ℂ C) (x : I) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i ∈ orbit (B) S.mem x, OrbitProjector.entry p S x i = c * δ i := by
  obtain ⟨c,eq⟩ := OrbitProjector.proportional p S x
  refine ⟨c,?_,eq⟩
  have non := OrbitProjector.diagonal_mass_ne p S hs x
  rw [eq x (self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_labels S) x)] at non
  exact left_ne_zero_of_mul (left_ne_zero_of_mul non)

theorem separated_columns (S : ClosedSimpleClasses ℂ C) (x y z : I)
    (hy : y ∈ orbit (B) S.mem x) (hz : z ∈ orbit (B) S.mem x)
    (sep : normSeparated y z) (a : I) (ay : (B).Occurs a x y) :
    ∃ b, S.mem b ∧ minorTwo a b x y z ≠ 0 := by
  obtain ⟨c,nc,eq⟩ := projector_factor p hs S x
  by_contra! all
  have prop : (product a x y : ℂ) * OrbitProjector.entry p S x z =
      (product a x z : ℂ) * OrbitProjector.entry p S x y := by
    unfold OrbitProjector.entry
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro b hb
    have e := sub_eq_zero.mp (all b (mem_filter.mp hb).2)
    rw [← mul_assoc,← mul_assoc]
    apply congrArg (· * δ b)
    unfold product at *
    exact_mod_cast e
  have nz : (product a x y : ℂ) ≠ 0 := by
    have h := (Perron.occurs ..).mp ay
    unfold Perron.N at h
    unfold product
    exact_mod_cast h
  have ratio : (product a x y : ℂ) * δ z = (product a x z : ℂ) * δ y := by
    apply mul_left_cancel₀ nc
    rw [mul_left_comm c,mul_left_comm c (product a x z : ℂ),← eq z hz,← eq y hy]
    exact prop
  have dz : δ z ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := z.rep) (p.iso.app z.rep)
  have ne : (product a x z : ℂ) ≠ 0 := left_ne_zero_of_mul (ratio.symm.trans_ne (mul_ne_zero nz dz))
  apply sep (((product a x y : ℚ) / (product a x z : ℚ)) ^ 2)
  rw [squaredNorm_eq_pivotal_sq p hs,squaredNorm_eq_pivotal_sq p hs,← div_pow,
    Rat.cast_pow,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  exact congrArg (· ^ 2) ((div_eq_div_iff dz ne).mpr (by rw [mul_comm]; exact ratio.symm))

end PrimeOrbit
end CatLib.Frobenius.Tower
