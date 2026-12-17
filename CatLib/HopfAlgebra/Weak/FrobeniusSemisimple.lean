/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:14:19 +08:00
-/
module

public import CatLib.HopfAlgebra.Weak.FrobeniusSystem
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-! # Separable Frobenius systems on semisimple algebras (EGNO 7.23.11)

For a matrix algebra use the weighted trace with weights `(w i)⁻¹`, where
the `w i` are nonzero and sum to one. The dual families are `w j • Eᵢⱼ`
and `Eⱼᵢ`. This works in arbitrary characteristic, even when the size of
a matrix block vanishes in the field. Products and transport along algebra
isomorphisms then give the desired structure by Wedderburn–Artin.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusSystem

universe u v w
variable {k : Type u} [Field k]

/-- Split the weight one into any positive number of nonzero terms. -/
theorem exists_weights (k : Type u) [Field k] [Infinite k] (n : ℕ) (hn : 0 < n) :
    ∃ w : Fin n → k, (∀ i, w i ≠ 0) ∧ ∑ i, w i = 1 := by
  classical
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨fun _ ↦ 1, by simp, by simp⟩
    obtain ⟨w, hw, hs⟩ := ih (Nat.pos_of_ne_zero h)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    refine ⟨Fin.cons a (fun i ↦ (1 - a) * w i), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha.1
      | succ i => simpa using mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha.2)) (hw i)
    · simp [Fin.sum_univ_succ, ← Finset.mul_sum, hs]

section Matrix

variable {n : ℕ} (w : Fin n → k)

/-- The trace of the product with the diagonal matrix with entries `(w i)⁻¹`. -/
def weightedTrace : Module.Dual k (Matrix (Fin n) (Fin n) k) where
  toFun a := ∑ i, a i i * (w i)⁻¹
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum, mul_assoc]

theorem weightedTrace_mul_single (a : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) (c : k) :
    weightedTrace w (a * Matrix.single i j c) = a j i * c * (w j)⁻¹ := by
  change ∑ r, (a * Matrix.single i j c) r r * (w r)⁻¹ = _
  rw [Finset.sum_eq_single j, Matrix.mul_single_apply_same]
  · intro r _ hr
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hr, zero_mul]
  · simp

theorem weightedTrace_single_mul (a : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) (c : k) :
    weightedTrace w (Matrix.single i j c * a) = c * a j i * (w i)⁻¹ := by
  change ∑ r, (Matrix.single i j c * a) r r * (w r)⁻¹ = _
  rw [Finset.sum_eq_single i, Matrix.single_mul_apply_same]
  · intro r _ hr
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hr, zero_mul]
  · simp

/-- A separable Frobenius system on a full matrix algebra. -/
def matrix (hw : ∀ i, w i ≠ 0) (hs : ∑ i, w i = 1) :
    FrobeniusSystem k (Matrix (Fin n) (Fin n) k) where
  ι := ULift.{u} (Fin n × Fin n)
  φ := weightedTrace w
  p a := Matrix.single a.down.1 a.down.2 (w a.down.2)
  q a := Matrix.single a.down.2 a.down.1 1
  left a := by
    refine (Equiv.sum_comp (Equiv.ulift : ULift.{u} (Fin n × Fin n) ≃ _) (fun ij : Fin n × Fin n ↦
      weightedTrace w (a * Matrix.single ij.1 ij.2 (w ij.2)) • Matrix.single ij.2 ij.1 1)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [weightedTrace_mul_single, mul_inv_cancel_right₀ (hw _), Matrix.smul_single,
      smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single a).symm
  right a := by
    refine (Equiv.sum_comp (Equiv.ulift : ULift.{u} (Fin n × Fin n) ≃ _) (fun ij : Fin n × Fin n ↦
      weightedTrace w (Matrix.single ij.2 ij.1 1 * a) • Matrix.single ij.1 ij.2 (w ij.2))).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [weightedTrace_single_mul, one_mul, Matrix.smul_single, smul_eq_mul,
      inv_mul_cancel_right₀ (hw _)]
    exact (Matrix.matrix_eq_sum_single a).symm
  normalized := by
    refine (Equiv.sum_comp (Equiv.ulift : ULift.{u} (Fin n × Fin n) ≃ _) (fun ij : Fin n × Fin n ↦
      Matrix.single ij.1 ij.2 (w ij.2) * Matrix.single ij.2 ij.1 1)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.single_mul_single_same, mul_one]
    have h (i : Fin n) : ∑ j, Matrix.single i i (w j) = Matrix.single i i 1 := by
      exact (map_sum (Matrix.singleAddMonoidHom i i) w Finset.univ).symm.trans
        (congrArg (Matrix.single i i) hs)
    simp_rw [h]
    exact Matrix.sum_single_one

end Matrix

section Pi

variable {I : Type} [Fintype I] [DecidableEq I] {R : I → Type v}
    [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] (s : ∀ i, FrobeniusSystem k (R i))

/-- The direct product of the Frobenius forms uses blockwise dual families. -/
def pi : FrobeniusSystem k (∀ i, R i) where
  ι := Σ i, (s i).ι
  φ := LinearMap.lsum k R k fun i ↦ (s i).φ
  p a := Pi.single a.1 ((s a.1).p a.2)
  q a := Pi.single a.1 ((s a.1).q a.2)
  left a := by
    rw [Fintype.sum_sigma]
    simp only [← Pi.single_mul_right, LinearMap.lsum_piSingle]
    change (∑ i, ∑ j, (s i).φ (a i * (s i).p j) •
      LinearMap.single k R i ((s i).q j)) = a
    simp_rw [← map_smul, ← map_sum, (s _).left]
    exact LinearMap.sum_single_apply R a
  right a := by
    rw [Fintype.sum_sigma]
    simp only [← Pi.single_mul_left, LinearMap.lsum_piSingle]
    change (∑ i, ∑ j, (s i).φ ((s i).q j * a i) •
      LinearMap.single k R i ((s i).p j)) = a
    simp_rw [← map_smul, ← map_sum, (s _).right]
    exact LinearMap.sum_single_apply R a
  normalized := by
    rw [Fintype.sum_sigma]
    simp only [← Pi.single_mul]
    change (∑ i, ∑ j, LinearMap.single k R i ((s i).p j * (s i).q j)) = 1
    simp_rw [← map_sum, (s _).normalized]
    exact LinearMap.sum_single_apply R (1 : ∀ i, R i)

end Pi

/-- Pull back a system across an algebra isomorphism. Reindexing the finite
families permits arbitrary universes for the source and target algebras. -/
def ofAlgEquiv {R : Type v} {S : Type w} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    (e : R ≃ₐ[k] S) (s : FrobeniusSystem k S) : FrobeniusSystem k R := by
  let f : ULift.{v} (Fin (Fintype.card s.ι)) ≃ s.ι :=
    Equiv.ulift.trans (Fintype.equivFin _).symm
  refine {
    ι := ULift.{v} (Fin (Fintype.card s.ι))
    φ := s.φ.comp e.toLinearMap
    p := fun i ↦ e.symm (s.p (f i))
    q := fun i ↦ e.symm (s.q (f i))
    left := ?_
    right := ?_
    normalized := ?_ }
  · intro a
    apply e.injective
    simp only [map_sum, map_smul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      map_mul, AlgEquiv.apply_symm_apply]
    exact (Equiv.sum_comp f fun i ↦ s.φ (e a * s.p i) • s.q i).trans (s.left _)
  · intro a
    apply e.injective
    simp only [map_sum, map_smul, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      map_mul, AlgEquiv.apply_symm_apply]
    exact (Equiv.sum_comp f fun i ↦ s.φ (s.q i * e a) • s.p i).trans (s.right _)
  · apply e.injective
    simp only [map_sum, map_mul, AlgEquiv.apply_symm_apply, map_one]
    exact (Equiv.sum_comp f fun i ↦ s.p i * s.q i).trans s.normalized

/-- Every finite-dimensional semisimple algebra over an algebraically closed
field admits a separable Frobenius system. No condition on the characteristic
or on the dimensions of simple modules is needed. -/
theorem exists_of_semisimple (k : Type u) (R : Type v) [Field k] [IsAlgClosed k]
    [Ring R] [Algebra k R] [IsSemisimpleRing R] [FiniteDimensional k R] :
    Nonempty (FrobeniusSystem k R) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k R
  choose w hw hs using fun i ↦ exists_weights k (d i) (Nat.pos_of_ne_zero (hd i).out)
  exact ⟨ofAlgEquiv e (pi fun i ↦ matrix (w i) (hw i) (hs i))⟩

end CatLib.FrobeniusSystem
