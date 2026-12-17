/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:28:05 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicMomentInequality
public import CatLib.Classification.RankFour.CubicFrameCasimir
public import CatLib.Classification.RankFour.CubicReciprocalBound

/-! # Common cubic arithmetic data for the two categorical spectra -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.Parameters
open IntermediateField
open scoped Classical

/-- The positive integer formal codegree of the rational row. -/
def CubicFrame.rationalCodegree {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d) : ℕ :=
  (∑ i,F.r i^2).natAbs

theorem CubicFrame.rationalCodegree_pos {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d) :
    0<F.rationalCodegree ∧ (F.rationalCodegree:ℤ)=∑ i,F.r i^2 := by
  have pos : 0<∑ i,F.r i^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨0,Finset.mem_univ _,by simp [F.rational.1]⟩
  exact ⟨Int.natAbs_pos.mpr pos.ne',Int.natAbs_of_nonneg pos.le⟩

theorem CubicFrame.reciprocal_zero {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d) :
    F.reciprocal 0=1/F.rationalCodegree := by
  have cast : (F.rationalCodegree:ℂ)=∑ i,(F.r i:ℂ)^2 := by exact_mod_cast F.rationalCodegree_pos.2
  change ((∑ i,(F.r i:ℂ)^2)⁻¹).re=_
  rw [←cast,←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.ofReal_re,one_div]

/-- Any family of three lifts for the same field merely reorders all the
conjugates occurring in a frame. -/
theorem CubicFrame.reindex_values {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d)
    (K : IntermediateField ℚ ℂ) (gen : adjoin ℚ (Set.range d)=K)
    (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K),τ i x=σ i x) :
    ∃ π : Equiv.Perm (Fin 3),∀ i (x : K),τ i x=F.τ (π i) x := by
  subst K
  refine ⟨σ.trans F.σ.symm,fun i x => ?_⟩
  simp only [lift,F.lift_eq,Equiv.trans_apply,Equiv.apply_symm_apply]

/-- Traces, norms, reciprocal masses and positivity of one actual cubic frame.
The indexing of the three lifts may be chosen independently of the frame. -/
theorem CubicFrame.arithmetic_data {P : Parameters} {d : Fin 4→ℂ} (F : CubicFrame P d)
    (ch : P.IsCharacter d) (K : IntermediateField ℚ ℂ) (gen : adjoin ℚ (Set.range d)=K)
    (H : ℂ) (he : ∑ i,d i^2=H) (full : IntermediateField.adjoin ℚ {H}=K)
    (normalized : F.HasNormalizedCodegree H)
    (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)) (lift : ∀ i (x : K),τ i x=σ i x) :
    let v (i : Fin 3) := (τ i H).re
    let f := F.rationalCodegree
    let u := ∑ i,F.reciprocal i^2
    (∀ i,(v i:ℂ)=τ i H) ∧ (∀ i,0<v i) ∧ 1/(f:ℝ)+(∑ i,(v i)⁻¹)=1 ∧
      u=(1/(f:ℝ))^2+∑ i,(v i)⁻¹^2 ∧
      ∃ A s : ℕ,0<A ∧ 0<s ∧ (∑ i,v i)=(f:ℝ)*A ∧ (∏ i,v i)=(f:ℝ)^3*s^2 ∧
        (casimirTrace P.tensor:ℝ)=(∑ i,v i)+f ∧
        u=1-2*(1/(f:ℝ))+2*(1/(f:ℝ))^2-2*(∑ i,v i)/(∏ i,v i) ∧
        (3≤f → (1-1/(f:ℝ))^2/2+(1/(f:ℝ))^2≤u) := by
  intro v f u
  let v₀ (i : Fin 3) := (F.τ i H).re
  have full' : IntermediateField.adjoin ℚ {∑ i,d i^2}=adjoin ℚ (Set.range d) := by rw [he,full,gen]
  obtain ⟨z,pos,_,sum,_⟩ := F.conjugate_codegrees ch full'
  rw [he] at z pos sum
  obtain ⟨π,swap⟩ := F.reindex_values K gen σ τ lift
  have mem : H∈K := by rw [←full];exact mem_adjoin_simple_self ℚ H
  have re (i) : v i=v₀ (π i) := congrArg Complex.re (swap i ⟨H,mem⟩)
  have zv (i) : (v i:ℂ)=τ i H := by rw [re];exact (z (π i)).trans (swap i ⟨H,mem⟩).symm
  have vp (i) : 0<v i := re i ▸ pos (π i)
  have recip : 1/(f:ℝ)+(∑ i,(v i)⁻¹)=1 := by
    simp only [re,Equiv.sum_comp π (fun j => (v₀ j)⁻¹)]
    exact sum
  have vec (i : Fin 3) : F.reciprocal i.succ=(v₀ i)⁻¹ := by
    change ((F.τ i (∑ j,d j^2))⁻¹).re=_
    rw [he,←z i,←Complex.ofReal_inv,Complex.ofReal_re]
  have uval : u=(1/(f:ℝ))^2+∑ i,(v i)⁻¹^2 := by
    dsimp only [u]
    rw [Fin.sum_univ_succ,F.reciprocal_zero]
    simp only [vec,re,Equiv.sum_comp π (fun j => (v₀ j)⁻¹^2)]
    rfl
  have lower := F.reciprocal_square_lower ch full' (he ▸ normalized)
  obtain ⟨A,s,ap,sp,tr,norm,_⟩ := normalized
  have sm : (∑ i,v i)=(∑ i,v₀ i) := by simp only [re,Equiv.sum_comp π v₀]
  have pm : (∏ i,v i)=(∏ i,v₀ i) := by simp only [re,Equiv.prod_comp π v₀]
  refine ⟨zv,vp,recip,uval,A,s,ap,sp,sm.trans tr,pm.trans norm,?_,?_,?_⟩
  · have h := casimirTrace_eq_sum_roots _ _ (F.casimirPolynomial ch)
    rw [Fin.sum_univ_succ] at h
    change (casimirTrace P.tensor:ℂ)=(∑ j,(F.r j:ℂ)^2)+∑ i,F.τ i (∑ j,d j^2) at h
    have cast : (f:ℂ)=∑ i,(F.r i:ℂ)^2 := by exact_mod_cast F.rationalCodegree_pos.2
    rw [he,←cast] at h
    rw [sm,add_comm]
    simpa only [Complex.intCast_re,Complex.add_re,Complex.natCast_re,Complex.re_sum] using congrArg Complex.re h
  · exact uval.trans (cubic_reciprocal_mass v vp _ recip)
  · intro large
    have h := lower large
    rw [he] at h
    change (1-1/(f:ℝ))^2/2≤∑ i,(v₀ i)⁻¹^2 at h
    rw [uval]
    simp only [re,Equiv.sum_comp π (fun j => (v₀ j)⁻¹^2)]
    linarith only [h]

end CatLib.RankFour.Parameters
