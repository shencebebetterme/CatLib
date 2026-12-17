/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Quadratic.QuadraticEmbeddings

/-! # Converting the categorical projector quotients to quadratic integers -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- Integer norms give the two divisibilities in Ostrik's argument. When the
norms agree, three explicit quotient traces are integers as well. -/
theorem quadratic_divisibilities (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (τ : ℂ ≃+* ℂ) (pair : ∀ z : L, ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z:ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z:ℂ)*τ z)
    {x y : ℂ} (hx : x ∈ L) (hy : y ∈ L) (nx : x ≠ 0) (ny : y ≠ 0)
    (b b' g : ℤ) (hg : g ≠ 0) (bx : (b:ℂ)=x*τ x) (by_ : (b':ℂ)=y*τ y)
    (ix : IsIntegral ℤ (y/x)) (ig : IsIntegral ℤ (y/g)) (iy : IsIntegral ℤ (y/τ y)) :
    b ∣ b' ∧ g^2 ∣ b' ∧ (b=b' → ∃ T T' S : ℤ,
      (T:ℂ)=x/y+τ x/τ y ∧ (T':ℂ)=x/τ y+τ x/y ∧ (S:ℂ)=y/τ y+τ y/y) := by
  have closed {v : ℂ} (hv : v ∈ L) : τ v ∈ L := by
    let z : L := ⟨v,hv⟩
    have e := (pair z).1
    have eq : τ v = (Algebra.trace ℚ L z : ℚ)-v := by linear_combination -e
    rw [eq]
    exact L.sub_mem (L.algebraMap_mem _) hv
  have invol {v : ℂ} (hv : v ∈ L) : τ (τ v)=v := by
    have e := (pair (⟨v,hv⟩ : L)).1
    have e' := congrArg τ e
    simp only [map_ratCast,map_add] at e'
    change _ = v+τ v at e
    change _ = τ v+τ (τ v) at e'
    linear_combination e-e'
  have nsx := (_root_.map_ne_zero τ).mpr nx
  have nsy := (_root_.map_ne_zero τ).mpr ny
  have ng : (g:ℂ)≠0 := by exact_mod_cast hg
  obtain ⟨_,z,_,ze⟩ := quadratic_trace_norm_integers L pair (L.div_mem hy hx) ix
  obtain ⟨_,v,_,ve⟩ := quadratic_trace_norm_integers L pair (L.div_mem hy (L.intCast_mem g)) ig
  constructor
  · refine ⟨z,?_⟩
    have q : (b':ℂ)=(b:ℂ)*z := by rw [bx,by_,ze,map_div₀]; field_simp
    exact_mod_cast q
  constructor
  · refine ⟨v,?_⟩
    have q : (b':ℂ)=(g:ℂ)^2*v := by rw [by_,ve,map_div₀,map_intCast]; field_simp
    exact_mod_cast q
  intro e
  have eq : x*τ x=y*τ y := bx.symm.trans ((congrArg (fun i : ℤ => (i:ℂ)) e).trans by_)
  have ii : IsIntegral ℤ (τ y/τ x) := by
    have h := ix.map τ.toRingHom.toIntAlgHom
    change IsIntegral ℤ (τ (y/x)) at h
    simpa using h
  have ux : IsIntegral ℤ (x/y) := by
    have q : x/y=τ y/τ x := (div_eq_div_iff ny nsx).mpr (eq.trans (mul_comm _ _))
    rw [q]; exact ii
  have ux' : IsIntegral ℤ (x/τ y) := by
    have q : x/τ y = (y/τ y)*(τ y/τ x) := by field_simp; linear_combination eq
    rw [q]; exact iy.mul ii
  obtain ⟨T,_,t,_⟩ := quadratic_trace_norm_integers L pair (L.div_mem hx hy) ux
  obtain ⟨T',_,t',_⟩ := quadratic_trace_norm_integers L pair (L.div_mem hx (closed hy)) ux'
  obtain ⟨S,_,s,_⟩ := quadratic_trace_norm_integers L pair (L.div_mem hy (closed hy)) iy
  exact ⟨T,T',S,by simpa using t,by simpa [invol hy] using t',by simpa [invol hy] using s⟩

end CatLib.RankThree
