/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:14:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BinaryTriple
public import CatLib.FusionCategory.Frobenius.OrbitCompression

/-! # A strict Frobenius–Perron bound for repeated constituents

If the square of the pivotal dimension is not an integer, every
row of the action shares a column with another row. Consequently
its squared Euclidean norm is strictly less than the squared FP
dimension. A repeated entry forces a row or column of norm at least
the square root of five.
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
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}
local notation "d" => IntrinsicSphericalization.simpleDimension C
variable (p : PivotalStructure C) (hs : p.IsSpherical) {i : SimpleClass C}
local notation "δ" => fun j : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep j)

private theorem dimension_row (a i : I) :
    ∑ j : I, (N a.rep i.rep j.rep : ℂ) * δ j = δ a * δ i :=
  (pivotalDimension_sum_simples ℂ p (a.rep ⊗ i.rep)).symm.trans
    (pivotalDimension_tensor ℂ p a.rep i.rep)

include hs in
theorem shared_column (nonint : ∀ m : ℕ, δ a ^ 2 ≠ m) (i : I) :
    ∃ j k : I, k ≠ i ∧ N a.rep i.rep j.rep ≠ 0 ∧ N a.rep k.rep j.rep ≠ 0 := by
  by_contra! isolated
  have dual : δ (fusionDualClass ℂ a) = δ a :=
    (pivotalDimension_dual_conj p a).trans (sphericalDimension_real p hs a.rep)
  apply nonint (∑ j : I, N a.rep i.rep j.rep ^ 2)
  apply mul_right_cancel₀ (show δ i ≠ 0 from
    simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app _))
  rw [sq,mul_assoc,← dimension_row p a i,mul_sum,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases z : N a.rep i.rep j.rep = 0
  · simp [z]
  have e := dimension_row p (fusionDualClass ℂ a) j
  dsimp only at dual ⊢
  simp only [dual_nat] at e
  rw [dual,sum_eq_single_of_mem i (mem_univ _) (fun k _ ne => by
    rw [isolated j k ne z,Nat.cast_zero,zero_mul])] at e
  rw [mul_left_comm,← e,Nat.cast_pow,sq,mul_assoc]

include hs in
theorem row_norm_lt (nonint : ∀ m : ℕ, δ a ^ 2 ≠ m) (i : I) :
    ∑ j, Perron.N a i j ^ 2 < Perron.f a ^ 2 := by
  obtain ⟨j,k,ne,nz,nk⟩ := shared_column p hs nonint i
  have bound (j : I) : Perron.N a i j * Perron.f i ≤ Perron.f a * Perron.f j := by
    rw [← Perron.col]
    exact single_le_sum (f := fun u => Perron.N a u j * Perron.f u)
      (fun u _ => mul_nonneg (Perron.nonneg ..) (Perron.pos u).le) (mem_univ i)
  have lt : Perron.N a i j * Perron.f i < Perron.f a * Perron.f j := by
    rw [← Perron.col,← add_sum_erase _ _ (mem_univ i)]
    apply lt_add_of_pos_right
    exact sum_pos' (fun u _ => mul_nonneg (Perron.nonneg ..) (Perron.pos u).le)
      ⟨k,mem_erase.mpr ⟨ne,mem_univ _⟩,mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nk)) (Perron.pos k)⟩
  apply (mul_lt_mul_iff_left₀ (Perron.pos i)).mp
  rw [pow_two (Perron.f a),mul_assoc,← Perron.row a i,sum_mul,mul_sum]
  apply sum_lt_sum
  · intro u _
    rw [sq,mul_assoc,mul_left_comm (Perron.f a)]
    exact mul_le_mul_of_nonneg_left (bound u) (Perron.nonneg ..)
  refine ⟨j,mem_univ _,?_⟩
  rw [sq,mul_assoc,mul_left_comm (Perron.f a)]
  exact mul_lt_mul_of_pos_left lt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz))

include hs in
private theorem five_of_row (nonint : ∀ m : ℕ, δ a ^ 2 ≠ m) {j k : I} (ne : k ≠ j)
    (large : 2 ≤ N a.rep i.rep j.rep) (nz : N a.rep i.rep k.rep ≠ 0) : 5 < Perron.f a ^ 2 := by
  apply lt_of_le_of_lt _ (row_norm_lt p hs nonint i)
  have lo : (2 : ℝ) ≤ Perron.N a i j := by unfold Perron.N; exact_mod_cast large
  have hi : (1 : ℝ) ≤ Perron.N a i k := by unfold Perron.N; exact_mod_cast Nat.pos_of_ne_zero nz
  rw [← add_sum_erase _ _ (mem_univ j)]
  have h := single_le_sum (f := fun u => Perron.N a i u ^ 2) (fun _ _ => sq_nonneg _)
    (mem_erase.mpr ⟨ne,mem_univ k⟩)
  nlinarith

include hs in
theorem five_lt_of_repeated (nonint : ∀ m : ℕ, δ a ^ 2 ≠ m) {j : I}
    (large : 2 ≤ N a.rep i.rep j.rep) : 5 < Perron.f a ^ 2 := by
  obtain ⟨w,k,ne,nz,nk⟩ := shared_column p hs nonint i
  by_cases e : w = j
  · subst w
    have dual : δ (fusionDualClass ℂ a) = δ a :=
      (pivotalDimension_dual_conj p a).trans (sphericalDimension_real p hs a.rep)
    rw [← Perron.f_dual a]
    apply five_of_row p hs (a := fusionDualClass ℂ a) (i := j) (by rw [dual]; exact nonint) ne
    · rw [dual_nat]; exact large
    rw [dual_nat]; exact nk
  exact five_of_row p hs nonint e large nz

end PrimeOrbit
end CatLib.Frobenius.Tower
