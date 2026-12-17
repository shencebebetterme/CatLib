/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:53:30 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticRepeatedOrbit

/-! # The nonexceptional quartic cutoff from the two codegree spectra

The maximal signed codegree gives a least signed reciprocal at index zero.
Permuting only the other three coordinates in the numerical estimates
leaves both reciprocal moments and the integral orbit invariant.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside

private theorem third_as_product (r : Fin 4 → ℝ) (nz : ∀ i, r i≠0) :
    third (r 0) (r 1) (r 2) (r 3)=(∏ i,r i)*(∑ i,1/r i) := by
  simp only [third,Fin.sum_univ_four,Fin.prod_univ_four]
  field_simp [nz]
  ring

/-- Lemmas 9.2 and 9.4 imply the cutoff from normalized, oriented
Frobenius–Perron and signed reciprocal orbits. The trace domination
input is the inequality on the two actual Casimir traces. -/
theorem cutoff_of_oriented_orbit (checked : CheckedThrough 41)
    (ρ : (ℂ ≃ₐ[ℚ] ℂ) →* Equiv.Perm (Fin 4)) (transitive : ∀ i j, ∃ σ, ρ σ i=j)
    (comm : ∀ σ τ, Commute (ρ σ) (ρ τ))
    (p q α : Fin 4 → ℝ) (pp : ∀ i, 0<p i) (qp : ∀ i, 0<q i)
    (sump : ∑ i,p i=1) (sumq : ∑ i,q i=1) (ratio : ∀ i,p i=α i*q i)
    (strict : p 0<q 0) (least : ∀ i, q 0≤q i)
    (int : ∀ i, IsIntegral ℤ (α i:ℂ)) (move : ∀ σ i, σ (α i:ℂ)=(α (ρ σ i):ℂ))
    (quot : ∀ i j, IsIntegral ℤ ((α i:ℂ)/(α j:ℂ)))
    (s : ℕ) (sn : 0<s) (norm : ∏ i,α i=(s:ℝ)^2)
    (tr : (∑ i, 1/q i)≤∑ i, 1/p i) (budget : (∑ i,(p i)^2)+(∑ i,(q i)^2)≤4/5) :
    1/950<p 0 := by
  by_contra! high
  have aval (i) : α i=p i/q i := (eq_div_iff (qp i).ne').mpr (ratio i).symm
  have ap (i) : 0<α i := (aval i) ▸ div_pos (pp i) (qp i)
  have a0 : α 0<1 := by rw [aval,div_lt_one (qp 0)]; exact strict
  have integral : IsIntegral ℤ (∑ i,(α i:ℂ)) := IsIntegral.sum _ (fun i _ => int i)
  obtain ⟨t,ht⟩ := integer_of_fixed_complex integral (by
    intro σ
    rw [map_sum]; simp only [move]
    exact Equiv.sum_comp (ρ σ) (fun i => (α i:ℂ)))
  have rt : (t:ℝ)=∑ i, α i := by exact_mod_cast ht
  have product : (s:ℝ)^2*(∏ i,q i)=∏ i,p i := by
    simp only [ratio,Finset.prod_mul_distrib,norm]
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) (fun i => q i.succ) Finset.univ_nonempty
  let e := Equiv.swap (1:Fin 4) j.succ
  have zero : e 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  have one : e 1=j.succ := Equiv.swap_apply_left ..
  have second (i : Fin 3) : q (e 1)≤q (e i.succ) := by
    obtain ⟨v,hv⟩ := Fin.exists_succ_eq_of_ne_zero
      (show e i.succ≠0 from fun h => i.succ_ne_zero (e.injective (h.trans zero.symm)))
    rw [one,← hv]; exact hj _ (Finset.mem_univ _)
  let P (i : Fin 4) := p (e i)
  let Q (i : Fin 4) := q (e i)
  have hp : P 0=p 0 := by simp [P,zero]
  have hq : Q 0=q 0 := by simp [Q,zero]
  have ep := Equiv.sum_comp e p
  have eq := Equiv.sum_comp e q
  have dp : ∏ i,P i=∏ i,p i := Equiv.prod_comp e p
  have dq : ∏ i,Q i=∏ i,q i := Equiv.prod_comp e q
  have pr : (s:ℝ)^2*(∏ i,Q i)=∏ i,P i := by rw [dp,dq,product]
  have e3 : (s:ℝ)^2*third (Q 0) (Q 1) (Q 2) (Q 3)≤third (P 0) (P 1) (P 2) (P 3) := by
    rw [third_as_product Q (fun i => (qp _).ne'),third_as_product P (fun i => (pp _).ne'),← mul_assoc,pr,dp]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => (pp i).le))
    exact (Equiv.sum_comp e (fun i => 1/q i)).trans_le (tr.trans_eq (Equiv.sum_comp e (fun i => 1/p i)).symm)
  have b : (∑ i,(P i)^2)+(∑ i,(Q i)^2)≤4/5 := by
    dsimp only [P,Q]; rw [Equiv.sum_comp e (fun i => (p i)^2),Equiv.sum_comp e (fun i => (q i)^2)]
    exact budget
  have tra : (t:ℝ)=∑ i,P i/Q i := rt.trans ((Equiv.sum_comp e α).symm.trans (Finset.sum_congr rfl fun i _ => aval _))
  obtain ⟨h,small,_,bound⟩ := outside_trace_bounds (P 0) (P 1) (P 2) (P 3) (Q 0) (Q 1) (Q 2) (Q 3) s t
    (pp _) (pp _) (pp _) (pp _) (hp ▸ high) (by rw [hp,hq]; exact strict.le) (hq ▸ least _) (second 1) (second 2)
    (by simpa [P,Fin.sum_univ_four,add_assoc] using ep.trans sump)
    (by simpa [Q,Fin.sum_univ_four,add_assoc] using eq.trans sumq) sn
    (by simpa only [Fin.prod_univ_four] using pr) e3
    (by simpa only [squareSum,Fin.sum_univ_four] using b)
    (by simpa only [Fin.sum_univ_four] using tra)
  have norms : ∏ i,α i=1 ∨ ∏ i,α i=4 := by rcases h with rfl|rfl <;> norm_num at norm ⊢ <;> tauto
  have correction : (∑ i : Fin 3, weight (α i.succ))<17/20 := by
    by_cases separate : Function.Injective α
    · exact correction_of_distinct_orbit_of_check checked ρ transitive comm α int separate move quot ap a0.le
        (by rw [← rt]; exact_mod_cast bound) norms
    · exact correction_of_repeated_orbit ρ transitive α int separate move ap a0 norms
  have corrected : (∑ i : Fin 3, (1/3*α i.succ+1/2)^2/(α i.succ^2+1)) < 17/20 := by
    simpa only [weight,one_div,div_eq_mul_inv,mul_comm,one_mul] using correction
  exact (not_lt_of_ge high) (quartic_cutoff_of_conjugate_estimate p q α sump sumq ratio
    (Or.inl ⟨budget,hq ▸ small,corrected⟩))

end CatLib.RankFour.QuarticBounds.Outside
