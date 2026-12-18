/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:10:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossOrbit

/-! # Right action compressed to an arbitrary left orbit

Left averaging commutes with every right multiplication. On one left
orbit this gives a common eigenvector for all the compressed matrices,
even though the matrices need not form a representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ

namespace Cross

/-- Integer matrices commuting with the left action of the stage. -/
def Intertwiner (n : ℕ) (F : I → I → ℤ) : Prop :=
  ∀ a ∈ T n, ∀ i j, ∑ t, M a i t * F t j = ∑ t, F i t * M a t j

theorem right_intertwiner (n : ℕ) (z : I) : Intertwiner n (fun t j => M t z j) :=
  fun a _ i j => signedCoefficient_assoc C a i z j

private theorem intertwine {n : ℕ} {F : I → I → ℤ} (hf : Intertwiner n F) (x j : I) :
    ∑ t, d x * d t * kernel (piece C n) (idx n) x t * (F t j : ℂ) =
    ∑ t, (F x t : ℂ) * (d t * d j * kernel (piece C n) (idx n) t j) := by
  simp_rw [left_entry]
  simp only [sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := univ)]
  refine sum_congr rfl fun a ha => ?_
  have eq : ∑ t, (M a x t : ℂ) * (F t j : ℂ) =
      ∑ t, (F x t : ℂ) * (M a t j : ℂ) := by
    exact_mod_cast hf a (mem_filter.mp ha).2 x j
  simp_rw [mul_assoc]
  rw [← mul_sum,← mul_sum,eq,mul_sum,mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- The same scalar works at every output in the orbit. -/
theorem compressed_action {n : ℕ} {F : I → I → ℤ} (hf : Intertwiner n F) (x : I) :
    ∃ c : ℂ, ∀ j ∈ piece C n x, c * d j =
      ∑ t ∈ univ.filter (· ∈ piece C n x), (F t j : ℂ) * d t := by
  let s := simpleDoubleDualIso (C := C) ℂ
  have nz : (idx n x : ℂ) ≠ 0 :=
    left_ne_zero_of_mul ((index_weight s x n).symm.trans_ne (categoricalDimOfIso_ne_zero ℂ s))
  refine ⟨(∑ t, (F x t : ℂ) * d t * kernel (piece C n) (idx n) t x) /
    (d x * idx n x),?_⟩
  intro j hj
  rw [div_mul_eq_mul_div,div_eq_iff (mul_ne_zero ((signed_weights C).nonzero x) nz)]
  refine Eq.trans ?_ ((intertwine hf x j).symm.trans ?_)
  · rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [kernel,(piece_eq_iff ..).mpr hj]
    ring
  rw [sum_filter,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [kernel,piece_eq_iff,ite_mul,mul_ite,mul_zero,zero_mul]
  split <;> ring

/-- Integrality follows on the integer span of the orbit dimensions. -/
theorem compressed_integral {n : ℕ} {F : I → I → ℤ} (hf : Intertwiner n F) (x : I) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ ∀ j ∈ piece C n x, c * d j =
      ∑ t ∈ univ.filter (· ∈ piece C n x), (F t j : ℂ) * d t := by
  obtain ⟨c,h⟩ := compressed_action hf x
  refine ⟨c,?_,h⟩
  let L := Submodule.span ℤ (d '' piece C n x)
  have gen (i : I) (hi : i ∈ piece C n x) : d i ∈ L :=
    Submodule.subset_span ⟨i,hi,rfl⟩
  have ne : L ≠ ⊥ := by
    intro e
    have v := gen x ((piece_eq_iff ..).mp rfl)
    rw [e,Submodule.mem_bot] at v
    exact (signed_weights C).nonzero x v
  refine isIntegral_of_smul_mem_submodule L ne
    (Submodule.fg_span ((Set.toFinite _).image _)) c ?_
  intro w hw
  change c * w ∈ L
  induction hw using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨i,hi,rfl⟩ := hmem
    rw [h i hi]
    apply Submodule.sum_mem
    intro t ht
    rw [← zsmul_eq_mul]
    exact Submodule.smul_mem _ _ (gen _ (mem_filter.mp ht).2)
  | zero => rw [mul_zero]; exact L.zero_mem
  | add _ _ _ _ a b => rw [mul_add]; exact L.add_mem a b
  | smul r _ _ a => rw [mul_smul_comm]; exact L.smul_mem r a

/-- Apply the orbit block to an integer relation. -/
def compress (n : ℕ) (x : I) (F : I → I → ℤ) (r : I → ℤ) (t : I) : ℤ :=
  if t ∈ piece C n x then ∑ j, r j * F t j else 0

theorem evaluate_compress {n : ℕ} {F : I → I → ℤ} (hf : Intertwiner n F) (x : I) {r : I → ℤ}
    (supp : ∀ j, r j ≠ 0 → j ∈ piece C n x) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ evaluate C (compress n x F r) = c * evaluate C r := by
  obtain ⟨c,hc,act⟩ := compressed_integral hf x
  refine ⟨c,hc,?_⟩
  simp only [evaluate,LinearMap.coe_mk,AddHom.coe_mk,compress,apply_ite Int.cast,
    Int.cast_zero,ite_mul,zero_mul,← sum_filter,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : r j = 0
  · simp [h]
  rw [mul_left_comm,act j (supp j h),mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

end Cross
end CatLib.Frobenius.Tower
