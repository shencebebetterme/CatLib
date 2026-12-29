/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:49:24 +08:00
-/
module

public import CatLib.FusionRing.Reindex
public import CatLib.Modular.Realization
import CatLib.Modular.DatumOfBasis

/-! # Changing the labels of modular data

Pull back rows, columns, twists and the integral row ring together.
Categorifications transport along the same bijection without changing
the underlying category or ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum

open CategoryTheory Matrix
set_option backward.isDefEq.respectTransparency false
variable {I J K : Type*} [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (D : ModularDatum K I) (e : J ≃ I)

/-- The isomorphism on the integral row lattice induced by precomposition. -/
def reindexRows :
    D.rowRing ≃+* D.rowRing.map (RingEquiv.piCongrLeft (fun _ : I => K) e).symm.toRingHom :=
  (RingEquiv.piCongrLeft (fun _ : I => K) e).symm.subringMap

/-- The same modular datum on the new indexing type. -/
def reindex : ModularDatum K J where
  vacuum := e.symm D.vacuum
  S := D.S.submatrix e e
  T i := D.T (e i)
  symmetric := by ext i j; exact D.symmetric.apply _ _
  dim_ne_zero i := by simpa only [submatrix_apply, Equiv.apply_symm_apply] using D.dim_ne_zero (e i)
  dim_vacuum := by simp only [submatrix_apply, Equiv.apply_symm_apply, D.dim_vacuum]
  rowRing := D.rowRing.map (RingEquiv.piCongrLeft (fun _ : I => K) e).symm.toRingHom
  based := (D.based.map (D.reindexRows e)).reindex e
  basis_apply i j := by
    rw [BasedRingData.reindex_basis]
    change (D.based.basis (e i)).val (e j) = D.S (e i) (e j) / D.S (e (e.symm D.vacuum)) (e j)
    rw [Equiv.apply_symm_apply, D.basis_apply]
  dim_dual i := by
    change D.S (e (e.symm D.vacuum)) (e (e.symm (D.based.dual (e i)))) = D.S _ _
    simp only [Equiv.apply_symm_apply, D.dim_dual]
  invertible_S := (Matrix.isUnit_submatrix_equiv e e).mpr D.invertible_S
  T_vacuum := by rw [Equiv.apply_symm_apply, D.T_vacuum]
  cubic := by
    obtain ⟨t, ht⟩ := D.cubic
    refine ⟨t, ?_⟩
    let A := reindexAlgEquiv K K e.symm
    have h : A (diagonal (fun i => (D.T i : K))) = diagonal (fun j => (D.T (e j) : K)) :=
      submatrix_diagonal_equiv (fun i => (D.T i : K)) e
    have eq := congrArg A ht
    rw [map_pow, map_mul, h, map_smul, map_pow] at eq
    exact eq
  commute_sq := by
    let A := reindexAlgEquiv K K e.symm
    have h : A (diagonal (fun i => (D.T i : K))) = diagonal (fun j => (D.T (e j) : K)) :=
      submatrix_diagonal_equiv (fun i => (D.T i : K)) e
    have eq := D.commute_sq.map A
    rw [map_pow, h] at eq
    exact eq

@[simp] theorem reindex_vacuum : (D.reindex e).vacuum = e.symm D.vacuum := rfl

@[simp] theorem reindex_S (i j : J) : (D.reindex e).S i j = D.S (e i) (e j) := rfl

@[simp] theorem reindex_T (i : J) : (D.reindex e).T i = D.T (e i) := rfl

@[simp] theorem reindex_basis (i : J) :
    (D.reindex e).based.basis i = D.reindexRows e (D.based.basis (e i)) :=
  BasedRingData.reindex_basis _ _ _

@[simp] theorem reindex_coeff (i j k : J) :
    (D.reindex e).based.coeff i j k = D.based.coeff (e i) (e j) (e k) := by
  change ((D.based.map (D.reindexRows e)).reindex e).coeff i j k = _
  rw [BasedRingData.reindex_coeff, BasedRingData.map_coeff]

variable {D}
variable {C : Type*} [Category* C] [BraidedFusionCategory K C]

/-- Relabel every simple and pull back the same based-ring isomorphism. -/
def Categorification.reindex (Q : D.Categorification C) : (D.reindex e).Categorification C where
  ringEquiv := (D.reindexRows e).symm.trans Q.ringEquiv
  indices := e.trans Q.indices
  on_basis i := by
    rw [D.reindex_basis]
    exact (congrArg Q.ringEquiv ((D.reindexRows e).symm_apply_apply _)).trans (Q.on_basis _)
  ribbon := Q.ribbon
  modular := Q.modular
  sMatrix_eq i j := Q.sMatrix_eq _ _
  twist_eq i := Q.twist_eq _

/-- Forget the intermediate choice of new labels. -/
def Categorification.unreindex (Q : (D.reindex e).Categorification C) :
    D.Categorification C where
  ringEquiv := (D.reindexRows e).trans Q.ringEquiv
  indices := e.symm.trans Q.indices
  on_basis i := by
    have h := Q.on_basis (e.symm i)
    rw [D.reindex_basis, e.apply_symm_apply] at h
    exact h
  ribbon := Q.ribbon
  modular := Q.modular
  sMatrix_eq i j := by simpa using Q.sMatrix_eq (e.symm i) (e.symm j)
  twist_eq i := by simpa using Q.twist_eq (e.symm i)

variable (D)

theorem reindex_realizable_iff : (D.reindex e).IsRealizable ↔ D.IsRealizable := by
  constructor
  · rintro ⟨X, hX, hF, ⟨Q⟩⟩
    exact ⟨X,hX,hF,⟨Q.unreindex e⟩⟩
  · rintro ⟨X, hX, hF, ⟨Q⟩⟩
    exact ⟨X,hX,hF,⟨Q.reindex e⟩⟩

end CatLib.ModularDatum
