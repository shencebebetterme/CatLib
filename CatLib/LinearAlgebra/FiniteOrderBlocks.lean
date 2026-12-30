/-
Copyright (c) 2026 shence.
Authors: shence, Ce Shen
Joint eigenbasis argument copyright (c) 2026 Ce Shen.
Created: 2026-12-30 08:33:35 +08:00
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Simultaneous diagonalization of commuting periodic operators

A family of commuting semisimple endomorphisms of a finite-dimensional
space over an algebraically closed field admits a common eigenbasis.
The index set may be infinite. For a periodic family the period can
depend on the member, provided each period is nonzero in the field.

The joint eigenbasis argument is extracted from
`CatLib.FusionCategory.Frobenius.DiagonalBound`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix Module
open scoped Classical

variable {F : Type*} [Field F] [IsAlgClosed F]
  {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {J : Type*}

/-- Joint eigenvectors indexed by the dimension, with eigencharacters
in the second component. -/
theorem joint_eigenbasis (A : J → End F V)
    (comm : Pairwise fun i j => Commute (A i) (A j))
    (semi : ∀ i, (A i).IsFinitelySemisimple) :
    ∃ (b : Basis (Fin (finrank F V)) F V) (χ : Fin (finrank F V) → J → F),
      ∀ i j, A i (b j) = χ j i • b j := by
  let E (χ : J → F) := ⨅ i, (A i).maxGenEigenspace (χ i)
  let S := ⋃ χ, (E χ : Set V)
  have span : Submodule.span F S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq,E] using
      End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        A comm (fun i => End.iSup_maxGenEigenspace_eq_top _)
  have chosen := Submodule.exists_fun_fin_finrank_span_eq F S
  rw [span,finrank_top] at chosen
  obtain ⟨v,hv,total,independent⟩ := chosen
  let b := Basis.mk independent (le_of_eq total.symm)
  choose χ hχ using fun i => Set.mem_iUnion.mp (hv i)
  refine ⟨b,χ,fun i j => ?_⟩
  have m : b j ∈ (A i).maxGenEigenspace (χ j i) :=
    (iInf_le (fun t => (A t).maxGenEigenspace (χ j t)) i)
      (by rw [show b j = v j by simp [b]]; exact hχ j)
  rw [(semi i).maxGenEigenspace_eq_eigenspace] at m
  exact End.mem_eigenspace_iff.mp m

/-- A prime-to-characteristic period on each operator suffices. -/
theorem periodic_eigenbasis (A : J → End F V)
    (comm : Pairwise fun i j => Commute (A i) (A j))
    (per : ∀ i, ∃ n : ℕ, (n : F) ≠ 0 ∧ A i ^ n = 1) :
    ∃ (b : Basis (Fin (finrank F V)) F V) (χ : Fin (finrank F V) → J → F),
      ∀ i j, A i (b j) = χ j i • b j := by
  refine joint_eigenbasis A comm fun i => ?_
  obtain ⟨n,hn,e⟩ := per i
  apply End.IsSemisimple.isFinitelySemisimple
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : F) (n := n) hn one_ne_zero).squarefree
  simp [e]

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A single change of coordinates diagonalizes all the matrices. -/
theorem periodic_family_diagonalize (A : J → Matrix ι ι F)
    (comm : Pairwise fun i j => Commute (A i) (A j))
    (per : ∀ i, ∃ n : ℕ, (n : F) ≠ 0 ∧ A i ^ n = 1) :
    ∃ U : (Matrix ι ι F)ˣ, ∀ i, (U.val * A i * (U⁻¹).val).IsDiag := by
  let s := Pi.basisFun F ι
  let T := fun i => toLinAlgEquiv s (A i)
  have h (i) : ∃ n : ℕ, (n : F) ≠ 0 ∧ T i ^ n = 1 := by
    obtain ⟨n,v,e⟩ := per i
    exact ⟨n,v,by rw [show T i = toLinAlgEquiv s (A i) from rfl, ← map_pow,e,map_one]⟩
  obtain ⟨v,z,eig⟩ := periodic_eigenbasis T
    (fun i j ne => (comm ne).map (toLinAlgEquiv s)) h
  let e : ι ≃ Fin (finrank F (ι → F)) := Fintype.equivFinOfCardEq (by simp)
  let b := v.reindex e.symm
  let U : (Matrix ι ι F)ˣ := ⟨b.toMatrix s,s.toMatrix b,
    b.toMatrix_mul_toMatrix_flip s,s.toMatrix_mul_toMatrix_flip b⟩
  refine ⟨U,fun k => ?_⟩
  change (b.toMatrix s * A k * s.toMatrix b).IsDiag
  have mat : LinearMap.toMatrix s s (T k) = A k := LinearMap.toMatrix_toLin s s _
  rw [← mat,basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  intro i j hij
  have q : T k (b j) = z (e j) k • b j := by
    simpa only [b,Basis.reindex_apply,Equiv.symm_symm] using eig k (e j)
  simp [LinearMap.toMatrix_apply,q,hij]

theorem periodic_pair_diagonalize {n m : ℕ} [NeZero (n : F)] [NeZero (m : F)]
    {A B : Matrix ι ι F} (p : A ^ n = 1) (q : B ^ m = 1) (comm : A * B = B * A) :
    ∃ U : (Matrix ι ι F)ˣ, (U.val * A * (U⁻¹).val).IsDiag ∧ (U.val * B * (U⁻¹).val).IsDiag := by
  let f : Bool → Matrix ι ι F := fun i => if i then B else A
  have c : Pairwise fun i j => Commute (f i) (f j) := by
    rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact comm
    · exact comm.symm
    exact (h rfl).elim
  have d (i) : ∃ t : ℕ, (t : F) ≠ 0 ∧ f i ^ t = 1 := by
    cases i
    · exact ⟨n,NeZero.ne _,p⟩
    exact ⟨m,NeZero.ne _,q⟩
  obtain ⟨U,h⟩ := periodic_family_diagonalize f c d
  exact ⟨U,h false,h true⟩

end CatLib
