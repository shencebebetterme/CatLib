/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:59:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairEscape

/-! # Commutation forced by a two-label orbit

A self-dual pair commutes with the entire acting stage. Expanding
x a x for a mixing actor then gives commutation within the pair.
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

namespace Perron

theorem commutes_stage {n : ℕ} {x y : I} (pair : piece C n x = {x,y})
    (dx : δ x = x) (dy : δ y = y) {a : I} (ha : a ∈ T n) (j : I) :
    N x a j = N a x j := by
  have xx : N x a x = N a x x := by
    have eq := (B).coeff_cyclic x a x
    change (B).coeff x a (δ x) = (B).coeff a x (δ x) at eq
    rw [dx] at eq
    have val (b c t : I) : (B).coeff b c t = (fusionMultiplicity ℂ b.rep c.rep t.rep : ℤ) :=
      fusionClassBasis_mul_coeff ℂ b c t
    rw [val,val] at eq
    unfold N
    exact_mod_cast eq
  have rest (i : I) (ne : i ≠ y) : N x a i = N a x i := by
    by_cases e : i = x
    · rwa [e]
    have off : i ∉ piece C n x := by simp [pair,e,ne]
    have left : N a x i = 0 := Classical.byContradiction fun nz =>
      off ⟨a,ha,(occurs ..).mpr nz⟩
    rw [left]
    by_contra nz
    have h := ((B).occurs_dual ..).mpr ((occurs ..).mpr nz)
    change (B).Occurs (δ a) (δ x) (δ i) at h
    rw [dx] at h
    exact off ((dual_stable_pair pair dx dy i).mp ⟨δ a,(closed_stage (B) n).dual ha,h⟩)
  by_cases e : j = y
  · subst j
    have h : ∑ i, (N x a i - N a x i) * f i = 0 := by
      simp only [sub_mul,sum_sub_distrib,row,mul_comm (f x),sub_self]
    rw [sum_eq_single_of_mem y (mem_univ _) (fun i _ ne => by rw [rest i ne,sub_self,zero_mul])] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pos y).ne')
  exact rest j e

theorem commutes_partner {n : ℕ} {x y : I} (pair : piece C n x = {x,y})
    (dx : δ x = x) (dy : δ y = y) (j : I) : N x y j = N y x j := by
  obtain ⟨a,ha,mix⟩ := (show y ∈ piece C n x by rw [pair]; simp)
  have h := assoc x a x j
  simp_rw [commutes_stage pair dx dy ha] at h
  have eq : ∑ i, N a x i * (N x i j - N i x j) = 0 := by
    simp only [mul_sub,sum_sub_distrib,h,sub_self]
  rw [sum_eq_single_of_mem y (mem_univ _)] at eq
  · exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ((occurs ..).mp mix))
  intro i _ ne
  by_cases z : N a x i = 0
  · rw [z,zero_mul]
  have hi : i ∈ piece C n x := ⟨a,ha,(occurs ..).mpr z⟩
  rw [pair] at hi
  rw [(show i = x ∨ i = y from hi).resolve_right ne,sub_self,mul_zero]

end Perron

/-- A single failure of commutation eliminates the pair at any depth. -/
theorem of_pair_noncommuting (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (pair : piece C n x = {x,y}) (dx : δ x = x)
    (noncommuting : ∃ a ∈ insert y (T n), ∃ j : I,
      fusionMultiplicity ℂ x.rep a.rep j.rep ≠ fusionMultiplicity ℂ a.rep x.rep j.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  have dy := pair_dual s pair dx fail
  obtain ⟨a,ha,j,ne⟩ := noncommuting
  apply ne
  have eq : Perron.N x a j = Perron.N a x j := by
    rcases ha with rfl | h
    · exact Perron.commutes_partner pair dx dy j
    exact Perron.commutes_stage pair dx dy h j
  unfold Perron.N at eq
  exact_mod_cast eq

end CatLib.Frobenius.Tower
