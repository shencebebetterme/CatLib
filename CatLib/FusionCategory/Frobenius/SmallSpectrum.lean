/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 12:55:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallGraph
public import CatLib.NumberTheory.TotalPositivity

/-! # Galois conjugacy for a signed incidence matrix with full-support eigenvectors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

def ConjugateMass (c : ℂ) (q : ℝ) : Prop := ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ c = (q : ℂ)

namespace SmallGraph

theorem max_conjugate {z : ℂ} (hz : IsIntegral ℤ z) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ τ : ℂ ≃ₐ[ℚ] ℂ, ‖τ z‖ ≤ ‖σ z‖ := by
  let a := hz.tower_top (A := ℚ)
  have fin : (Set.range (fun τ : ℂ ≃ₐ[ℚ] ℂ => τ z)).Finite := by
    apply (minpoly ℚ z).aroots ℂ |>.toFinset.finite_toSet |>.subset
    rintro _ ⟨τ,rfl⟩
    change τ z ∈ ((minpoly ℚ z).aroots ℂ).toFinset
    rw [Multiset.mem_toFinset, mem_aroots]
    exact ⟨minpoly.ne_zero a, by rw [← AlgEquiv.coe_toAlgHom,aeval_algHom_apply,minpoly.aeval,map_zero]⟩
  obtain ⟨y,hy,h⟩ := fin.toFinset.exists_max_image norm (by simpa using (Set.range_nonempty (fun τ : ℂ ≃ₐ[ℚ] ℂ => τ z)))
  obtain ⟨σ,rfl⟩ := fin.mem_toFinset.mp hy
  exact ⟨σ,fun τ => h _ (fin.mem_toFinset.mpr (Set.mem_range_self τ))⟩

variable {I : Type*} [Fintype I] [Nonempty I]
    (m : I → I → ℕ) (s : I → I → ℤ)
    (sym : ∀ i j, m i j = m j i) (sgn : ∀ i j, s i j = s j i)
    (bd : ∀ i j, (s i j).natAbs ≤ m i j)
    (par : ∀ i j, m i j = 1 → (s i j).natAbs = 1)
    {r : ℝ} (d : I → ℝ) (pos : ∀ i, 0 < d i)
    (fp : ∀ i, ∑ j, (m i j : ℝ) * d j = r * d i)
    {z : ℂ} (tp : IsTotallyPositiveAlgebraic z) (hz : IsIntegral ℤ z)
    (ev : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (t : ℂ), t ^ 2 = σ z →
      ∃ x : I → ℂ, (∀ i, x i ≠ 0) ∧ ∀ i, ∑ j, (s i j : ℂ) * x j = t * x i)

include sym bd pos fp ev in
theorem upper (σ : ℂ ≃ₐ[ℚ] ℂ) : ‖σ z‖ ≤ r ^ 2 := by
  obtain ⟨t,h⟩ := IsAlgClosed.exists_pow_nat_eq (σ z) (by decide : 0 < 2)
  obtain ⟨x,nz,e⟩ := ev σ t h
  rw [← h,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bound m s sym bd d pos fp x nz e) _

include sym sgn bd par pos fp tp hz ev in
theorem conjugacy (small : r < 2) : ConjugateMass z (r^2) := by
  obtain ⟨σ,largest⟩ := max_conjugate hz
  have positive (τ : ℂ ≃ₐ[ℚ] ℂ) : ∃ t : ℝ, 0 < t ∧ τ z = (t : ℂ) :=
    tp.choose_spec (τ.toAlgHom.comp (algebraicClosure ℚ ℂ).val)
  obtain ⟨q,p,h⟩ := positive σ
  have top : ‖σ z‖ = q := by rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  have spec : IndexSpectrum q := by
    have a := hz.map (σ.toAlgHom.restrictScalars ℤ)
    change IsIntegral ℤ (σ z) at a
    rw [h] at a
    refine ⟨p,(isIntegral_algebraMap_iff (R := ℤ) (A := ℝ)).mp a,fun τ => ?_⟩
    obtain ⟨t,pt,ht⟩ := positive (σ.trans τ)
    refine ⟨t,pt.le,?_,by rw [← h]; exact ht⟩
    simpa only [ht,top,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt] using largest (σ.trans τ)
  have b := upper m s sym bd d pos fp ev σ
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (σ z) (by decide : 0 < 2)
  obtain ⟨v,hv,e⟩ := ev σ t ht
  have rp := (norm_nonneg _).trans (bound m s sym bd d pos fp v hv e)
  obtain ⟨n,hn,en⟩ := spec.jones (by nlinarith)
  let u := 2 * Real.cos (Real.pi / n)
  have e' : q = u ^ 2 := by rw [en]; unfold u; ring
  obtain ⟨x,nz,ex⟩ := ev σ (u : ℂ) (by rw [h,e',Complex.ofReal_pow])
  exact ⟨σ,by rw [h,e',show u = r from exact_radius m s sym sgn bd par d pos fp n hn x nz ex small]⟩




def bipartite {J R : Type*} [Zero R] (a : I → J → R) : I ⊕ J → I ⊕ J → R
  | .inl i, .inr j => a i j
  | .inr j, .inl i => a i j
  | _, _ => 0

theorem rectangular {J : Type*} [Fintype J] (a : I → J → ℕ) (b : I → J → ℤ)
    (bounds : ∀ i j, (b i j).natAbs ≤ a i j)
    (parity : ∀ i j, a i j = 1 → (b i j).natAbs = 1)
    (f : I → ℝ) (g : J → ℝ) (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j)
    (left : ∀ i, ∑ j, (a i j : ℝ) * g j = r * f i)
    (right : ∀ j, ∑ i, (a i j : ℝ) * f i = r * g j)
    (x : I → ℂ) (y : J → ℂ) (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (u v : ℂ) (l : ∀ i, ∑ j, (b i j : ℂ) * y j = u * x i)
    (k : ∀ j, ∑ i, (b i j : ℂ) * x i = v * y j)
    (positive : IsTotallyPositiveAlgebraic (u*v)) (int : IsIntegral ℤ (u*v)) :
    ‖u*v‖ ≤ r^2 ∧ (r < 2 → ConjugateMass (u*v) (r^2)) := by
  let M := bipartite a
  let S := bipartite b
  have sm : ∀ i j, M i j = M j i := by rintro (i|i) (j|j) <;> rfl
  have ss : ∀ i j, S i j = S j i := by rintro (i|i) (j|j) <;> rfl
  have bl : ∀ i j, (S i j).natAbs ≤ M i j := by
    rintro (i|i) (j|j) <;> simp [M,S,bipartite,bounds]
  have pr : ∀ i j, M i j = 1 → (S i j).natAbs = 1 := by
    rintro (i|i) (j|j) <;> simp [M,S,bipartite] <;> apply parity
  let D := Sum.elim f g
  have hp : ∀ i, 0 < D i := by rintro (i|i) <;> simp [D,hf,hg]
  have e : ∀ i, ∑ j, (M i j : ℝ) * D j = r * D i := by
    rintro (i|i) <;> simp [M,D,bipartite,Fintype.sum_sum_type,left,right]
  have hn : u*v ≠ 0 := by
    obtain ⟨w,hw,eq⟩ := positive.choose_spec (algebraicClosure ℚ ℂ).val
    exact (show u*v = (w : ℂ) from eq) ▸ Complex.ofReal_ne_zero.mpr hw.ne'
  have ev' (σ : ℂ ≃ₐ[ℚ] ℂ) (t : ℂ) (ht : t ^ 2 = σ (u*v)) :
      ∃ X : I ⊕ J → ℂ, (∀ i, X i ≠ 0) ∧ ∀ i, ∑ j, (S i j : ℂ) * X j = t * X i := by
    have tn : t ≠ 0 := fun h => ((map_ne_zero_iff σ σ.injective).mpr hn) (by rw [← ht,h]; simp)
    let X := Sum.elim (fun i => σ u * σ (x i)) (fun j => t * σ (y j))
    refine ⟨X,?_,?_⟩
    · rintro (i|j)
      · exact mul_ne_zero ((map_ne_zero_iff σ σ.injective).mpr (left_ne_zero_of_mul hn))
          ((map_ne_zero_iff σ σ.injective).mpr (hx i))
      exact mul_ne_zero tn ((map_ne_zero_iff σ σ.injective).mpr (hy j))
    rintro (i|j)
    · have h := congrArg σ (l i)
      simp only [map_sum,map_mul,map_intCast] at h
      simp [X,S,bipartite,Fintype.sum_sum_type,mul_left_comm _ t,← mul_sum,h]
    have h := congrArg σ (k j)
    simp only [map_sum,map_mul,map_intCast] at h
    simp only [X,S,bipartite,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Int.cast_zero,
      zero_mul,sum_const_zero,add_zero]
    simp_rw [mul_left_comm _ (σ u),← mul_sum,h]
    rw [← mul_assoc t,← sq,ht,map_mul,mul_assoc]
  exact ⟨upper M S sm bl D hp e ev' (AlgEquiv.refl),conjugacy M S sm ss bl pr D hp e positive int ev'⟩

end SmallGraph
end CatLib.Frobenius
