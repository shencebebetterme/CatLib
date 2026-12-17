/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:19:12 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticRadicalCoordinates
public import CatLib.Classification.RankFour.QuarticRadicalPolynomial

/-! # The correction for the actual quotient orbit in the exceptional field -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Biquadratic
open IntermediateField Outside

theorem correction_of_orbit (D : ℂ) (dm : D ∈ adjoin ℚ {(Real.sqrt 2:ℂ),(Real.sqrt 5:ℂ)})
    (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (id₀ : ∀ z,τ 0 z=z)
    (dist : Function.Injective (fun i => τ i D)) (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4))
    (m₂ : ∀ σ i, σ (τ i (Real.sqrt 2:ℂ))=τ (ρ σ i) (Real.sqrt 2:ℂ))
    (m₅ : ∀ σ i, σ (τ i (Real.sqrt 5:ℂ))=τ (ρ σ i) (Real.sqrt 5:ℂ))
    (α : Fin 4 → ℝ) (int : ∀ i, IsIntegral ℤ (α i:ℂ))
    (move : ∀ σ i, σ (α i:ℂ)=(α (ρ σ i):ℂ))
    (quot : ∀ i j, IsIntegral ℤ ((α i:ℂ)/(α j:ℂ))) (pos : ∀ i, 0<α i)
    (small : α 0<1) (trace : ∑ i,α i≤16) (h : ℕ) (hp : 0<h) (norm : ∏ i,α i=(h:ℝ)^2) :
    (∑ i : Fin 3,(α i.succ+3)^2/(5*(α i.succ)^2+4))<41/10 := by
  classical
  have signs (x : ℝ) (n : ℤ) (sq : x^2=n) (i) : τ i (x:ℂ)=(x:ℂ) ∨ τ i (x:ℂ)= -(x:ℂ) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have eq : (x:ℂ)^2=n := by exact_mod_cast sq
    rw [← map_pow,eq,map_intCast]
  obtain ⟨e,zero,two,five⟩ := radical_numbering D _ _ τ id₀ dist dm
    (signs _ 2 (by norm_num)) (signs _ 5 (by norm_num))
  obtain ⟨v,val⟩ := exists_radical_coordinates α τ ρ int move m₂ m₅ e two five
  obtain ⟨P,r⟩ := exists_orbit_coefficients ρ _ int move e
  have roots : P.complexRoots (v.conjugate 0) (v.conjugate 1) (v.conjugate 2) (v.conjugate 3) := by
    simpa only [val] using r
  have atZero : v.conjugate 0=α 0 := (val 0).trans (congrArg α zero)
  have bounds := polynomialData_of_conjugates v P roots (fun i => val i ▸ pos _) (atZero ▸ small) h hp
    (by simpa only [val,Equiv.prod_comp] using norm) (fun i j => by simp only [val]; exact quot _ _)
  have tr := v.trace
  simp only [val,Equiv.sum_comp] at tr
  have max : v.t≤16 := by exact_mod_cast tr.trans_le trace
  have cut := correction_lt_of_polynomialData v max bounds (atZero ▸ small.le)
  let f (i : Fin 4) := (α i+3)^2/(5*(α i)^2+4)
  have sum := Equiv.sum_comp e f
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ f,zero] at sum
  rw [← add_left_cancel sum]
  simpa only [val,f] using cut

end CatLib.RankFour.QuarticBounds.Biquadratic
