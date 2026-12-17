/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:51:55 +08:00
-/
module

public import CatLib.Classification.RankFour.NearGroupElevenMoments
public import CatLib.NumberTheory.FiniteGaloisAverage

/-! # Averaging the eleven near-group moments over one finite Galois group -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open IntermediateField Polynomial

/-- Each indicator order can use its own conjugation. Averaging over one
normal closure puts all eleven inequalities on the same positive measure. -/
theorem nearGroup_six_of_paired_moments {B : Type*} [Fintype B]
    (m : ℕ) (w z : B → ℂ) (integral : ∀ b, IsIntegral ℚ (w b))
    (torsion : ∀ b, IsOfFinOrder (z b)) (mass : ∑ b,w b=1)
    (pos : ∀ (γ : ℂ ≃ₐ[ℚ] ℂ) b, 0≤(γ (w b)).re ∧ (γ (w b)).im=0)
    (low : ∀ γ : ℂ ≃ₐ[ℚ] ℂ, 1/3-2/(3*((m:ℝ)^2+12)) ≤
      ∑ b,if z b=1 then (γ (w b)).re else 0)
    (paired : ∀ n : ℕ, 0<n → n≤11 → ∃ τ : ℂ ≃ₐ[ℚ] ℂ, ∀ γ : ℂ ≃ₐ[ℚ] ℂ,
      let x := ∑ b,w b*z b^n
      (γ (x+τ x)).re ≤ if 3∣n then 1 else 1/3) : m≤6 := by
  classical
  let a : B ⊕ B → ℂ := Sum.elim w z
  have alg (i : B ⊕ B) : IsIntegral ℚ (a i) := by
    cases i with
    | inl b => exact integral b
    | inr b =>
      obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion b)
      exact ⟨X^n-C 1,monic_X_pow_sub_C 1 hn.ne',by simpa [a] using sub_eq_zero.mpr h⟩
  obtain ⟨N,hN,γ,orbit⟩ := finite_galois_average a alg
  let L := adjoin ℚ (Set.range a)
  let W (i : Fin N × B) := (γ i.1 (w i.2)).re/(N:ℝ)
  let Z (i : Fin N × B) := γ i.1 (z i.2)
  have positive : (0:ℝ)<N := by exact_mod_cast hN
  have scale (f : Fin N → ℝ) (c : ℝ) (h : ∀ i,c≤f i) : c≤(∑ i,f i)/N := by
    apply (le_div_iff₀ positive).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ : Fin N => c) (g:=f) (fun i _ => h i)
  apply nearGroup_coefficient_le_six_of_moments m W Z
  · exact fun i => div_nonneg (pos _ _).1 positive.le
  · intro i
    obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion i.2)
    exact Complex.norm_eq_one_of_pow_eq_one (show Z i^n=1 by simp [Z,←map_pow,h]) hn.ne'
  · simp only [W,Fintype.sum_prod_type,←Finset.sum_div,←Complex.re_sum,←map_sum,mass,map_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact div_self positive.ne'
  · have h := scale _ _ (fun j => low (γ j))
    convert h using 1
    simp [Z,W,Fintype.sum_prod_type,Finset.sum_div,ite_div]
  · intro n hn hi
    obtain ⟨τ,paired⟩ := paired n hn hi
    let x := ∑ b,w b*z b^n
    have mem : x∈L := L.sum_mem fun b _ => L.mul_mem
      (subset_adjoin ℚ _ ⟨Sum.inl b,rfl⟩) (L.toSubalgebra.pow_mem (subset_adjoin ℚ _ ⟨Sum.inr b,rfl⟩) n)
    obtain ⟨π,hπ⟩ := orbit τ
    have perm : (∑ j,(γ j (τ x)).re)=∑ j,(γ j x).re := by
      simp_rw [←fun j => hπ j x mem]
      exact Equiv.sum_comp π (fun j => (γ j x).re)
    have moment : (∑ i,W i*(Z i^n).re)=(∑ j,(γ j x).re)/N := by
      simp only [W,Z,Fintype.sum_prod_type,x,map_sum,Complex.re_sum,map_mul,map_pow,
        Complex.mul_re,fun j b => (pos (γ j) b).2,zero_mul,sub_zero,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [moment,div_le_iff₀ positive]
    have bound := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => paired (γ j))
    change (∑ j,(γ j (x+τ x)).re) ≤ _ at bound
    simp only [map_add,Complex.add_re,Finset.sum_add_distrib,perm,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    split_ifs at bound ⊢ <;> linarith

end CatLib.RankFour
