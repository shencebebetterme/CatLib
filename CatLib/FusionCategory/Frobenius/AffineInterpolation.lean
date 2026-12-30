/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:51:30 +08:00
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Polynomial curves through points of distinct degrees

Choose generators of the finite extensions. Their minimal polynomials
are pairwise coprime since the degrees are distinct. Interpolate each
coordinate by the Chinese remainder theorem and reduce modulo the
product. The degree of the pullback of the excluded hypersurface is
at most its total degree times the sum of the point degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k I J : Type} [Field k] [Fintype I] [Nonempty I] {E : I → Type}
  [∀ i, Field (E i)] [∀ i, Algebra k (E i)]

theorem interpolate (P : ∀ i, PowerBasis k (E i)) (inj : Function.Injective fun i => (P i).dim)
    (y : ∀ i, E i) : ∃ f : k[X], f.natDegree < ∑ i, (P i).dim ∧
      ∀ i, aeval (P i).gen f = y i := by
  classical
  let m (i : I) := minpoly k (P i).gen
  have mon (i : I) : (m i).Monic := minpoly.monic (P i).isIntegral_gen
  have deg (i : I) : (m i).natDegree = (P i).dim := (P i).natDegree_minpoly
  let S (i : I) := Ideal.span {m i}
  have max (i : I) : (S i).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (minpoly.irreducible (P i).isIntegral_gen)
  have cop : Pairwise (fun i j => IsCoprime (S i) (S j)) := by
    intro i j ne
    apply Ideal.isCoprime_of_isMaximal
    intro eq
    apply ne
    apply inj
    change (P i).dim = (P j).dim
    rw [← deg,← deg]
    exact natDegree_eq_of_degree_eq
      (degree_eq_degree_of_associated (Ideal.span_singleton_eq_span_singleton.mp eq))
  choose z _ hz using fun i => (P i).exists_eq_aeval (y i)
  obtain ⟨g,hg⟩ := Ideal.exists_forall_sub_mem_ideal (I := S) cop z
  let M := ∏ i, m i
  have hM : M.Monic := monic_prod_of_monic _ _ fun i _ => mon i
  have dM : M.natDegree = ∑ i, (P i).dim := by
    unfold M
    rw [natDegree_prod_of_monic _ _ (fun i _ => mon i)]
    simp only [deg]
  have ne : M ≠ 1 := by
    intro eq
    have pos : 0 < M.natDegree := by
      rw [dM]
      exact Finset.sum_pos (fun i _ => (P i).dim_pos) Finset.univ_nonempty
    simp [eq] at pos
  refine ⟨g %ₘ M,dM ▸ natDegree_modByMonic_lt g hM ne,fun i => ?_⟩
  have zero : aeval (P i).gen (m i) = 0 := minpoly.aeval _ _
  have all : aeval (P i).gen M = 0 := by
    unfold M
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) zero
  rw [modByMonic_eq_sub_mul_div,map_sub,map_mul,all,zero_mul,sub_zero,hz]
  apply sub_eq_zero.mp
  rw [← map_sub]
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (hg i)
  rw [hu,map_mul,zero,zero_mul]

theorem pullback_degree (D : MvPolynomial J k) (f : J → k[X]) {b : ℕ}
    (h : ∀ j, (f j).natDegree ≤ b) :
    (MvPolynomial.aeval f D).natDegree ≤ D.totalDegree * b := by
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro d hd
  apply natDegree_mul_le.trans
  rw [algebraMap_eq,natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans (le_trans ?_
    (Nat.mul_le_mul_right b (MvPolynomial.le_totalDegree hd)))
  rw [Finsupp.sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left _ (h j)

theorem pullback_value {L : Type} [Field L] [Algebra k L] (z : L)
    {f : J → k[X]} {x : J → L} (eq : ∀ j, aeval z (f j) = x j) (D : MvPolynomial J k) :
    aeval z (MvPolynomial.aeval f D) = MvPolynomial.aeval x D := by
  have e : (aeval z).comp (MvPolynomial.aeval f) = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X,eq]
  exact DFunLike.congr_fun e D

theorem through_open (P : ∀ i, PowerBasis k (E i))
    (inj : Function.Injective fun i => (P i).dim) (D : MvPolynomial J k)
    (x : ∀ i, J → E i) (openAt : ∀ i, MvPolynomial.aeval (x i) D ≠ 0) :
    ∃ f : J → k[X], (∀ j, (f j).natDegree < ∑ i, (P i).dim) ∧
      (∀ i j, aeval (P i).gen (f j) = x i j) ∧ MvPolynomial.aeval f D ≠ 0 ∧
      (MvPolynomial.aeval f D).natDegree ≤ D.totalDegree * ∑ i, (P i).dim := by
  choose f hf e using fun j => interpolate P inj (fun i => x i j)
  refine ⟨f,hf,fun i j => e j i,?_,pullback_degree D f fun j => (hf j).le⟩
  intro eq
  let i := Classical.arbitrary I
  have b := pullback_value (P i).gen (x := x i) (f := f) (fun j => e j i) D
  rw [eq,map_zero] at b
  exact openAt i b.symm

end CatLib.Frobenius.External.Companion.Affine
