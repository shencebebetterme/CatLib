/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:48:28 +08:00
-/
module

public import CatLib.FusionRing.Analysis.WeightedFourier

/-! # Uniqueness of the normalized fusion basis on positive rays

Theorem 2.17 of Liu, Palcoux and Wu, with "positive multiples" as
in its proof. Orthogonality first identifies the traces, then the norms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [Algebra ℂ A]
  [StarRing A] [StarModule ℂ A]

namespace FusionAlgebraBasis

theorem unique_rays (B : FusionAlgebraBasis I A) (D : FusionAlgebraBasis J A)
    (h : ∀ j, ∃ (i : I) (r : ℝ), 0 < r ∧ D.basis j = (r : ℂ) • B.basis i) :
    ∃! e : J ≃ I, ∀ j, D.basis j = B.basis (e j) := by
  choose f r hr b using h
  have hf : Function.Injective f := by
    intro j k e
    by_contra n
    have t : (r k : ℂ) • D.basis j = (r j : ℂ) • D.basis k := by
      rw [b j,b k,e,smul_comm]
    have u := congrArg (fun x => D.basis.repr x j) t
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,Module.Basis.repr_self_apply,ite_true,
      ite_eq_right (Ne.symm n),mul_one,mul_zero] at u
    exact (Complex.ofReal_ne_zero.mpr (hr k).ne') u
  have ht : B.trace = D.trace := by
    apply D.basis.ext
    intro j
    rw [D.trace_basis]
    split
    · next e => rw [e,D.basis_unit,← B.basis_unit,B.trace_basis,ite_eq_left rfl]
    · next e =>
      have u := hf.ne (Ne.symm e)
      rw [← one_mul (D.basis j),← star_one,← D.basis_unit,b,b,star_smul,
        smul_mul_assoc,mul_smul_comm,map_smul,map_smul,B.orthogonal,ite_eq_right u,smul_zero,smul_zero]
  have hc : Fintype.card J = Fintype.card I :=
    (Module.finrank_eq_card_basis D.basis).symm.trans (Module.finrank_eq_card_basis B.basis)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,hc⟩)
  have he (j : J) : D.basis j = B.basis (e j) := by
    have t := D.orthogonal j j
    rw [← ht,b j,star_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,B.orthogonal,
      ite_eq_left rfl,ite_eq_left rfl,smul_eq_mul,smul_eq_mul,mul_one,Complex.star_def,Complex.conj_ofReal,
      ← Complex.ofReal_mul,Complex.ofReal_eq_one] at t
    have hj : r j = 1 := by nlinarith [hr j]
    rw [b,hj,Complex.ofReal_one,one_smul]
    rfl
  refine ⟨e,he,fun d hd => ?_⟩
  ext j
  exact B.basis.injective ((hd j).symm.trans (he j))

end FusionAlgebraBasis

namespace FusionBialgebra
variable (P : FusionBialgebra I A)

theorem unique_basis (B : FusionAlgebraBasis J A)
    (h : ∀ j, ∃ (i : I) (r : ℝ), 0 < r ∧ P.fourier.symm (B.basis j) = (r : ℂ) • point i) :
    ∃! e : J ≃ I, ∀ j, B.basis j = P.atom (e j) := by
  simp_rw [← P.atomBasis_apply]
  apply P.fusionBasis.unique_rays B
  intro j
  obtain ⟨i,r,p,e⟩ := h j
  refine ⟨i,r * P.weight i,mul_pos p (P.weight_pos i),?_⟩
  change B.basis j = _ • P.atomBasis i
  rw [P.atomBasis_apply,← P.fourier.apply_symm_apply (B.basis j),e,map_smul,
    P.fourier_point,smul_smul,Complex.ofReal_mul]

/-- The normalized Fourier matrix is completely recovered from its
normalized basis and its positive weights. -/
def weights : P.fusionBasis.Weights where
  value := P.weight
  pos := P.weight_pos
  dual := P.weight_dual
  unit := P.weight_unit

theorem weights_fourier : P.weights.fourier = P.fourier := by
  apply LinearEquiv.ext
  intro f
  rw [expand_points f,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,P.weights.point_image,P.fourier_point]
  change f i • ((P.weight i : ℂ) • P.atomBasis i) = _
  rw [P.atomBasis_apply]

theorem weights_integral : P.weights.integral = P.integral := by
  apply LinearMap.ext
  intro f
  exact (P.integral_sum f).symm

end FusionBialgebra
end CatLib
