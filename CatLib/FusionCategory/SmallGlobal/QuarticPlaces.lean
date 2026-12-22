/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:26:56 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TenConductor
public import CatLib.FusionCategory.SmallGlobal.AntiTrace

/-! # Four embeddings paired by the sign change on a primitive root -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))


local notation "G" => ℂ ≃ₐ[ℚ] ℂ
local notation "E" => field P →ₐ[ℚ] ℂ
def place (γ : ℂ ≃ₐ[ℚ] ℂ) : E := γ.toAlgHom.comp (field P).val
local notation "e" => place P
local notation "I" => (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)

theorem paired_places (four : Module.finrank ℚ (field P) = 4) [Normal ℚ (field P)] (τ : G)
    (move : ∃ i, τ (d i) ≠ d i) (inv : ∀ i, τ (τ (d i)) = d i) :
    ∃ σ : G, e σ ≠ e I ∧ e σ ≠ e τ ∧ e (τ.trans σ) ≠ e I ∧ e (τ.trans σ) ≠ e τ ∧
      ∀ γ : G, e γ = e I ∨ e γ = e τ ∨ e γ = e σ ∨ e γ = e (τ.trans σ) := by
  have card : Fintype.card (E) = 4 := by rw [AlgHom.card,four]
  obtain ⟨i,hi⟩ := move
  have ne (γ : G) : e (τ.trans γ) ≠ e γ := fun h =>
    γ.injective.ne hi (DFunLike.congr_fun h (⟨_,mem P i⟩ : field P))
  have ne₀ : e τ ≠ e I := ne I
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({e τ,e I} : Finset (E))) (t := Finset.univ) (by simp [ne₀,card])
  obtain ⟨σ,ext⟩ := extend_complex_embedding (field P) j
  have eq : e σ = j := DFunLike.ext _ _ fun x => ext x
  rw [← eq] at hj
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  have sw (γ δ : G) (h : e (τ.trans γ) = e δ) : e γ = e (τ.trans δ) := by
    apply adjoin_algHom_ext ℚ
    rintro x ⟨k,rfl⟩
    have ht : τ (d k) ∈ field P := by
      exact (AlgEquiv.restrictNormal_commutes τ (field P) ⟨_,mem P k⟩) ▸
        (τ.restrictNormal (field P) ⟨_,mem P k⟩).property
    have v : γ (τ (τ (d k))) = δ (τ (d k)) := DFunLike.congr_fun h (⟨_,ht⟩ : field P)
    rw [inv k] at v
    exact v
  have n₁ : e (τ.trans σ) ≠ e I := fun h => hj.1 (sw _ _ h)
  have n₂ : e (τ.trans σ) ≠ e τ := by
    intro h
    apply hj.2
    rw [sw _ _ h]
    apply adjoin_algHom_ext ℚ
    rintro x ⟨k,rfl⟩
    exact inv k
  refine ⟨σ,hj.2,hj.1,n₁,n₂,fun γ => ?_⟩
  have full : ({e (τ.trans σ),e σ,e τ,e I} : Finset (E)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [ne σ,n₁,n₂,hj.1,hj.2,ne₀,card])
  have all := Finset.mem_univ (e γ)
  rw [← full] at all
  simp only [Finset.mem_insert,Finset.mem_singleton] at all
  tauto

end CatLib.SmallGlobal

namespace CatLib.SmallGlobal
open scoped Classical
theorem short_support {ι : Type*} [Fintype ι] (b c f : ι → ℂ) (t : ι → ℤ)
    (small : ∀ i, t i = 0 ∧ b i = 0 ∨ 4 ≤ t i) (total : ∑ i, t i = 10)
    (same : ∀ i, b i = 0 → c i = 0) (nz : ∀ i, f i ≠ 0)
    (bf : ∑ i, b i * f i = 0) (cf : ∑ i, c i * f i = 0)
    (bc : ∑ i, b i * c i = 0) (bb : ∑ i, b i ^ 2 = 5) (i : ι) (hi : c i ≠ 0) : False := by
  let u (j : ι) := c i * b j - b i * c j
  have uf : ∑ j, u j * f j = 0 := by
    simp only [u,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,bf,cf,mul_zero,sub_zero]
  have low (k) (h : u k ≠ 0) : 4 ≤ t k := (small k).resolve_left fun e =>
    h (by simp [u,e.2,same k e.2])
  have li : 4 ≤ t i := (small i).resolve_left fun h => hi (same _ h.2)
  have eq (j) : u j = 0 := by
    by_contra hj
    have ji : j ≠ i := by rintro rfl;exact hj (by unfold u;ring)
    have one (k) (_ : k ∈ Finset.univ) (kj : k ≠ j) : u k * f k = 0 := by
      by_cases ki : k = i
      · rw [ki];unfold u;ring
      suffices u k = 0 by simp [this]
      by_contra hk
      have sum := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({k,j,i} : Finset ι)) (f := t) (fun l _ _ => by have := small l;omega)
      rw [Finset.sum_insert (by simp [ki,kj]),Finset.sum_pair ji,total] at sum
      have := low k hk
      have := low j hj
      omega
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) one] at uf
    exact hj ((mul_eq_zero.mp uf).resolve_right (nz j))
  have h : ∑ j, (c i * (b j)^2 - b i * (b j * c j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have := eq j
    unfold u at this
    linear_combination b j * this
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,bc,bb] at h
  exact hi (by linear_combination h / 5)

end CatLib.SmallGlobal
