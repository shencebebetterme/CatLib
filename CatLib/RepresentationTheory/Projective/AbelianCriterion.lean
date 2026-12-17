/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:56:56 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CommutatorCharacter
public import CatLib.RepresentationTheory.Projective.DegreeDivisibility

/-! # Nondegenerate alternating commutators for an abelian group

If the scalar commutators distinguish all degrees then the projective
operators of any nonzero representation are linearly independent. Indeed,
they are simultaneous eigenvectors of conjugations with pairwise distinct
lists of eigenvalues. Applying this to a simple module proves simplicity
of the twisted algebra.
-/

public section
namespace CatLib.ProjectiveRep

open Module

set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]

/-- Common eigenvectors are independent if the whole family of operators
separates their eigenvalues. No individual operator needs to separate all
the eigenvectors. -/
theorem independent_of_joint_eigenvectors {ι τ V : Type*} [AddCommGroup V] [Module k V]
    [Fintype ι] (v : ι → V) (nz : ∀ i, v i ≠ 0)
    (T : τ → End k V) (μ : τ → ι → k) (eig : ∀ a i, T a (v i) = μ a i • v i)
    (sep : ∀ i j, i ≠ j → ∃ a, μ a i ≠ μ a j) : LinearIndependent k v := by
  classical
  have aux (s : Finset ι) (c : ι → k) (h : ∑ j ∈ s, c j • v j = 0) (i : ι) (hi : i ∈ s) :
      c i = 0 := by
    induction s using Finset.induction_on generalizing c i with
    | empty => simp at hi
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha] at h
      have rest (j : ι) (hj : j ∈ s) : c j = 0 := by
        obtain ⟨t, ht⟩ := sep j a (by rintro rfl; exact ha hj)
        let F : End k V := T t - μ t a • LinearMap.id
        have act (b : ι) : F (c b • v b) = (c b * (μ t b - μ t a)) • v b := by
          rw [map_smul, mul_smul]
          simp [F, eig, sub_smul]
        have eq := congrArg F h
        rw [map_add, act, sub_self, mul_zero, zero_smul, zero_add, map_sum, map_zero] at eq
        simp_rw [act] at eq
        exact (mul_eq_zero.mp (ih (fun b => c b * (μ t b - μ t a)) eq j hj)).resolve_right
          (sub_ne_zero.mpr ht)
      rcases Finset.mem_insert.mp hi with rfl|hm
      · rw [Finset.sum_eq_zero (fun j hj => by rw [rest j hj, zero_smul]), add_zero] at h
        exact (smul_eq_zero.mp h).resolve_right (nz _)
      · exact rest i hm
  exact Fintype.linearIndependent_iff.mpr (fun c h i => aux _ c h i (Finset.mem_univ _))

variable {G : Type*} [Group G] [IsMulCommutative G] [Fintype G]
  {ψ : G → G → kˣ} {B : Type*} [Ring B] [Algebra k B]
  (b : Basis G k B) (one : b 1 = 1) (prod : ∀ a c : G, b a * b c = (ψ a c : k) • b (a*c))
  (sep : ∀ i j : G, i ≠ j → ∃ a, commutatorScalar ψ a i ≠ commutatorScalar ψ a j)

include one prod sep in
/-- A nondegenerate alternating commutator forces the degree operators
of any nonzero projective module to be linearly independent. -/
theorem independent_projective_operators {V : Type*} [AddCommGroup V] [Module k V]
    [Nontrivial V] (α : B →ₐ[k] End k V) : LinearIndependent k (fun g => α (b g)) := by
  let T (a : G) : End k (End k V) :=
    (LinearMap.mulRight k (α (b a⁻¹))).comp (LinearMap.mulLeft k (α (b a)))
  let μ (a i : G) := (commutatorScalar ψ a i : k) * (ψ a a⁻¹ : k)
  refine independent_of_joint_eigenvectors _ ?_ T μ ?_ ?_
  · intro a
    have e : α (b a) * α (b a⁻¹) = (ψ a a⁻¹ : k) • (1 : End k V) := by
      rw [← map_mul, prod, mul_inv_cancel, one, map_smul, map_one]
    intro z
    rw [z, zero_mul] at e
    exact (smul_ne_zero (ψ a a⁻¹).ne_zero one_ne_zero) e.symm
  · intro a i
    have eq : b a * b i = (commutatorScalar ψ a i : k) • (b i * b a) := by
      rw [prod, prod, mul_comm' i a, smul_smul]
      simp [commutatorScalar]
    change α (b a) * α (b i) * α (b a⁻¹) = _
    rw [← map_mul, eq, ← map_mul, smul_mul_assoc, mul_assoc, prod, mul_inv_cancel,
      one, mul_smul_comm, mul_one, map_smul, map_smul, smul_smul]
  · intro i j hij
    obtain ⟨a, h⟩ := sep i j hij
    exact ⟨a, fun e => h (Units.ext (mul_right_cancel₀ (ψ a a⁻¹).ne_zero e))⟩

include one prod sep in
/-- The separated-commutator criterion for a twisted group algebra of an
abelian group over an algebraically closed field. -/
theorem isSimpleRing_of_separates [IsAlgClosed k] : IsSimpleRing B := by
  let : FiniteDimensional k B := Module.Finite.of_basis b
  let : Nontrivial B := ⟨0, b 1, (b.ne_zero 1).symm⟩
  let := IsArtinianRing.of_finite k B
  obtain ⟨S, hs⟩ := IsAtomic.exists_atom (Ideal B)
  let : IsSimpleModule B S := isSimpleModule_iff_isAtom.mpr hs
  let : Nontrivial S := IsSimpleModule.nontrivial B S
  let α : B →ₐ[k] End k S := Algebra.lsmul k k S
  have surj : Function.Surjective α := simple_lsmul_surjective k B S
  have le : finrank k B ≤ finrank k (End k S) := by
    rw [finrank_eq_card_basis b]
    exact (independent_projective_operators b one prod sep α).fintype_card_le_finrank
  have bij := OrzechProperty.bijective_of_surjective_of_finrank_le α.toLinearMap surj le
  let e := (AlgEquiv.ofBijective α bij).trans (LinearMap.toMatrixAlgEquiv (finBasis k S))
  let : NeZero (finrank k S) := ⟨finrank_pos.ne'⟩
  exact IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance

end CatLib.ProjectiveRep
