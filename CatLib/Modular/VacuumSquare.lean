/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:19:25 +08:00
-/
module

public import CatLib.Modular.SMatrixEquiv
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # The possible images of the vacuum

A simultaneous permutation preserving the unnormalized S-matrix
preserves the duality pairing. The tensor matrix of the image of the
unit has nonnegative integral inverse, namely the reindexed tensor
matrix of the preimage of the unit. In particular the image is an
invertible simple with trivial square.
-/

@[expose] public section
noncomputable section
namespace CatLib.SMatrixEquiv
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  {r : RibbonStructure C} {s : RibbonStructure D}
  (hr : r.IsModular k) (hs : s.IsModular k)
  (e : SimpleClass C ≃ SimpleClass D)
  (f : ∀ i j, r.sMatrix k i j = s.sMatrix k (e i) (e j))

local notation "u" => fusionUnitClass (C := C) k
local notation "v" => fusionUnitClass (C := D) k
local notation "x" => e u
local notation "y" => e.symm v

include hr hs f in
/-- The S-matrix determines charge conjugation without a marked vacuum. -/
theorem dual_of_labels (i : SimpleClass C) :
    e (fusionDualClass k i) = fusionDualClass k (e i) := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  by_contra ne
  have p := sMatrix_orthogonality_over k r hr (fusionDualClass k i) (fusionDualClass k i)
  have q := sMatrix_orthogonality_over k s hs (e (fusionDualClass k i)) (fusionDualClass k (e i))
  rw [fusionDualClass_involutive, ite_eq_left rfl] at p
  rw [fusionDualClass_involutive, ite_eq_right ne,← e.sum_comp] at q
  simp only [f] at p
  exact ribbonGlobalDimension_ne_zero_over k r hr (p.symm.trans q)

variable [CharZero k]

local notation "M" => fun i j : SimpleClass C =>
  fusionMultiplicity k (SimpleClass.rep y) (SimpleClass.rep i) (SimpleClass.rep j)
local notation "N" => fun i j : SimpleClass D =>
  fusionMultiplicity k (SimpleClass.rep x) (SimpleClass.rep i) (SimpleClass.rep j)

include hs f in
/-- The tensor matrices of the image and preimage of the unit become
mutually inverse after relabeling. These are the actual tensor multiplicities. -/
theorem shifted_product [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (j : SimpleClass C) (l : SimpleClass D) :
    ∑ i : SimpleClass C, (M) j i * (N) (e i) l = if l = e j then 1 else 0 := by
  let z (b : SimpleClass D) : ℕ := ∑ i : SimpleClass C, (M) j i * (N) (e i) b
  let t (b : SimpleClass D) : ℕ := if b = e j then 1 else 0
  suffices h : (fun b => (z b : k)) = (fun b => (t b : k)) from
    Nat.cast_injective (R := k) (congrFun h l)
  apply mulVec_injective_iff_isUnit.mpr (isUnit_sMatrix_over k s hs)
  funext a
  obtain ⟨a,rfl⟩ := e.surjective a
  apply mul_left_cancel₀ (ribbonSimpleDimensionOver_ne_zero k s (e a))
  have h₁ : s.sMatrix k (e a) (x) = ribbonSimpleDimensionOver k r a := by
    rw [← f, r.sMatrix_comm k, sMatrix_vacuum_over]
  have h₂ : r.sMatrix k a (y) = ribbonSimpleDimensionOver k s (e a) := by
    rw [f, e.apply_symm_apply, s.sMatrix_comm k, sMatrix_vacuum_over]
  simp only [mulVec,dotProduct,t,z,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Nat.cast_sum,
    Nat.cast_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : SimpleClass C, (↑((M) j i) : k) * (s.sMatrix k (e a) (x) * s.sMatrix k (e a) (e i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sMatrix_product_factored_over, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = r.sMatrix k a (y) * r.sMatrix k a j := by
      rw [sMatrix_product_factored_over, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h₁,← f]; ring
    _ = _ := by rw [h₂,f]

include hr hs f in
/-- A relabeling preserving S takes the unit to a self-inverse object. -/
theorem vacuum_square : Nonempty ((x).rep ⊗ (x).rep ≅ 𝟙_ D) := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  have hx : (x) = fusionDualClass k (x) := by
    simpa only [fusionDualClass_unit] using dual_of_labels hr hs e f u
  have hy : (y) = fusionDualClass k (y) := by
    apply e.injective
    rw [dual_of_labels hr hs e f,e.apply_symm_apply,fusionDualClass_unit]
  have a : (M) (y) u = 1 := by
    apply Nat.cast_injective (R := ℤ)
    rw [fusionMultiplicity_unit, ite_eq_left hy, Nat.cast_one]
  have b : (N) (x) v = 1 := by
    apply Nat.cast_injective (R := ℤ)
    rw [fusionMultiplicity_unit, ite_eq_left hx, Nat.cast_one]
  suffices h : ∀ i : SimpleClass D, (N) (x) i = if i = v then 1 else 0 from
    ⟨(iso_of_simple_multiplicities k _ v h).some ≪≫ fusionUnitClassRepIso k⟩
  intro i
  by_cases hi : i = v
  · rw [hi,ite_eq_left rfl,b]
  · have eq := shifted_product hs e f (y) i
    rw [e.apply_symm_apply,ite_eq_right hi, Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)] at eq
    simpa only [a, one_mul, ite_eq_right hi] using eq u (Finset.mem_univ _)

end CatLib.SMatrixEquiv
