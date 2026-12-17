/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:53:13 +08:00
-/
module

public import CatLib.Classification.RankFour.GradedSpherical
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.NumberTheory.CodegreeNorm

/-! # A nontrivial grading yields a pseudo-unitary Galois conjugate in rank four

The Casimir preserves every homogeneous block. In the two-by-two case the
neutral block gives a common integral quadratic polynomial for both global
dimensions, and the irrational Perron dimension makes that polynomial minimal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Matrix Polynomial CatLib.SelfDualSphericalization CatLib.FusionCenter
open scoped Classical

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {G : Type*} [Group G]

/-- Both global dimensions are roots of the characteristic polynomial of the
neutral Casimir block. Its degree is the rank of the neutral component. -/
theorem FusionGrading.neutral_dimension_polynomial {n : ℕ} (e : Fin n ≃ SimpleClass C)
    (γ : FusionGrading ℂ C G) (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree=Nat.card {i : SimpleClass C // γ.degree i=1} ∧
      aeval (categoricalDimOfIso ℂ s) P=0 ∧ aeval (fusionGlobalFPDim (C:=C) ℂ : ℂ) P=0 := by
  classical
  let t := categoryTable ℂ e
  let M := t.codegreeMatrix
  let deg (i : Fin n) := γ.degree (e i)
  let J := {i : Fin n // deg i=1}
  let A := M.submatrix (fun i : J => i.val) (fun i : J => i.val)
  have supported (i j l : Fin n) (hn : t i j l ≠ 0) : deg l = deg i * deg j := by
    apply γ.mul_degree
    change (fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) (e i) * (fusionClassBasis ℂ) (e j)) (e l) ≠ 0
    rw [fusionClassBasis_mul_coeff]
    exact_mod_cast hn
  have block (i j : Fin n) (ne : deg i≠deg j) : M i j=0 := by
    change (∑ a : Fin n, let m := Matrix.of fun b c => (t a b c:ℤ); m*m.transpose) i j=0
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    change (t a i l : ℤ)*(t a j l : ℤ)=0
    by_cases hi : t a i l=0
    · simp [hi]
    · have hj : t a j l=0 := by
        by_contra nonzero
        exact ne (mul_left_cancel ((supported _ _ _ hi).symm.trans (supported _ _ _ nonzero)))
      simp [hj]
  have root (z : ℂ) (h : ∃ v : Fin n → ℂ, v (e.symm (fusionUnitClass ℂ))≠0 ∧
      M.map (Int.castRingHom ℂ) *ᵥ v=z • v) : aeval z A.charpoly=0 := by
    obtain ⟨v,vu,hv⟩ := h
    let w : J → ℂ := fun j => v j.val
    have sp := PositiveBasis.spectrum_integer_matrix A z
    rw [show (fun a b : J => Classical.propDecidable (a=b)) = inferInstanceAs (DecidableEq J) from Subsingleton.elim ..] at sp
    apply sp.mp
    apply (mem_spectrum_iff_mulVec_eigen _ _).mpr
    refine ⟨w, ?_, funext fun i => ?_⟩
    · let j : J := ⟨e.symm (fusionUnitClass ℂ),by simp [deg,FusionGrading.degree_unit]⟩
      exact fun zero => vu (congrFun zero j)
    · let term := fun j : Fin n => (M i.val j : ℂ)*v j
      have full := congrFun hv i.val
      change (∑ j, term j)=z*v i.val at full
      change (∑ j : J, term j.val)=z*v i.val
      rw [←full,←Finset.sum_subtype (Finset.univ.filter (fun j : Fin n => deg j=1))
        (by intro x; simp) term]
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro j _ outside
      have ne : deg i.val ≠ deg j := fun eq => outside (by simp [←eq,i.property])
      simp [term,block _ _ ne]
  obtain ⟨a,b⟩ := category_dimension_eigenvectors e s p hs
  refine ⟨A.charpoly,A.charpoly_monic,?_,root _ a,root _ b⟩
  rw [Matrix.charpoly_natDegree_eq_dim,←Nat.card_eq_fintype_card]
  exact Nat.card_congr (e.subtypeEquiv (p := fun i => deg i=1) (q := fun j => γ.degree j=1)
    (fun _ => Iff.rfl))

namespace RankFour

/-- The grading reduction of §3.2. A nontrivial finite faithful grading of a
self-dual rank-four category gives a conjugate attaining the Perron dimension. -/
theorem conjugate_dimension_of_nontrivial_grading (sd : SelfDualSimples C)
    (hr : Fintype.card (SimpleClass C)=4) [Fintype G] [Nontrivial G]
    (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s)=(fusionGlobalFPDim (C:=C) ℂ : ℂ) := by
  classical
  by_cases wi : IsWeaklyIntegralFusion (C:=C) ℂ
  · obtain ⟨e,eq⟩ := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral wi
    exact ⟨AlgEquiv.refl,(categoricalDimOfIso_independent ℂ s e).trans eq⟩
  obtain ⟨p,hs⟩ := spherical_of_nontrivial_grading sd hr γ hf
  let D : ℂ := fusionGlobalFPDim (C:=C) ℂ
  let E := categoricalDimOfIso ℂ s
  obtain ⟨P,mon,deg,eroot,droot⟩ := γ.neutral_dimension_polynomial (Fintype.equivFinOfCardEq hr).symm s p hs
  rw [(grading_two_by_two γ hf hr wi).2 1] at deg
  have integral : IsIntegral ℤ D := ⟨P,mon,droot⟩
  have big : 2 ≤ (minpoly ℤ D).natDegree := by
    have pos := minpoly.natDegree_pos integral
    by_contra! small
    have one : (minpoly ℤ D).natDegree=1 := by omega
    obtain ⟨a,ha⟩ := minpoly.mem_range_of_degree_eq_one ℤ D
      ((degree_eq_natDegree (minpoly.ne_zero integral)).trans (by rw [one]; rfl))
    apply wi
    refine ⟨a,Complex.ofReal_injective ?_⟩
    simpa [D] using ha.symm
  have eq : minpoly ℤ D=P := Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff
    (minpoly.isIntegrallyClosed_dvd integral droot) (deg ▸ big)
    ((minpoly.monic integral).leadingCoeff.trans mon.leadingCoeff.symm)
  obtain ⟨σ,he⟩ := exists_complex_lift_of_minpoly_root integral (w:=E) (eq ▸ eroot)
  exact ⟨σ.symm,by change σ.symm E=D; rw [←he,AlgEquiv.symm_apply_apply]⟩

end RankFour
end CatLib
