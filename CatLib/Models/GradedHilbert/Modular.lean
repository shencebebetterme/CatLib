/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:35:18 +08:00
-/
module

public import CatLib.Models.GradedHilbert.RecouplingRibbon
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.FusionCategory.FusionChannels.Modularity

/-! # Modularity on the Hilbert representative

A categorical equivalence changes representatives of the simple classes. The
two categorical S-matrices agree entry by entry under that bijection, before
any normalization by the global dimension.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionChannels

namespace CatLib.GradedHilbert.Recoupled
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I} (A : N.Recoupling ℂ)
variable [BraidedCategory A.Space] [RigidCategory A.Space]
variable [Abelian (Recoupled A)] [Linear ℂ (Recoupled A)] [RigidCategory (Recoupled A)]
    [MonoidalPreadditive (Recoupled A)] [IsFusionCategory ℂ (Recoupled A)]
    [(forget A).Linear ℂ]

/-- The scalar of a ribbon trace is preserved by the forgetful tensor equivalence. -/
theorem scalar_trace (r : RibbonStructure A.Space) {X : Recoupled A} (f : X ⟶ X) :
    (TensorCategory.unitEndEquiv (k := ℂ) (C := Recoupled A)).symm ((ribbon A r).trace f) =
      (TensorCategory.unitEndEquiv (k := ℂ) (C := A.Space)).symm (r.trace ((forget A).map f)) := by
  let c := (TensorCategory.unitEndEquiv (k := ℂ) (C := A.Space)).symm (r.trace ((forget A).map f))
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := Recoupled A)).symm_apply_eq.mpr
  apply End.ext
  apply (forget A).map_injective
  change (forget A).map _ = (forget A).map (c • 𝟙 _)
  rw [forget_trace, Functor.map_smul, (forget A).map_id]
  exact (congrArg End.asHom ((TensorCategory.unitEndEquiv (k := ℂ) (C := A.Space)).apply_symm_apply _)).symm

/-- The S-entry for Hilbert simples is the S-entry for their underlying simple classes. -/
theorem sMatrix_entry (r : RibbonStructure A.Space) (i j : SimpleClass (Recoupled A)) :
    (ribbon A r).sMatrix ℂ i j =
      r.sMatrix ℂ (SimpleClass.mapEquivalence (forget A) i) (SimpleClass.mapEquivalence (forget A) j) := by
  unfold RibbonStructure.sMatrix
  rw [scalar_trace]
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := A.Space)).symm
  exact r.trace_doubleBraiding_iso (SimpleClass.mapRepIso (forget A) i).symm
    (SimpleClass.mapRepIso (forget A) j).symm

/-- Reuse a published numbering of the simple graded spaces on their Hilbert realization. -/
def numbering {J : Type*} (e : J ≃ SimpleClass A.Space) : J ≃ SimpleClass (Recoupled A) :=
  e.trans (SimpleClass.equivOfEquivalence (forget A).asEquivalence).symm

theorem sMatrix_numbered (r : RibbonStructure A.Space) {J : Type*} (e : J ≃ SimpleClass A.Space) :
    ((ribbon A r).sMatrix ℂ).submatrix (numbering A e) (numbering A e) =
      (r.sMatrix ℂ).submatrix e e := by
  ext i j
  let E := SimpleClass.equivOfEquivalence (forget A).asEquivalence
  change (ribbon A r).sMatrix ℂ (E.symm (e i)) (E.symm (e j)) = _
  have h := sMatrix_entry A r (E.symm (e i)) (E.symm (e j))
  change _ = r.sMatrix ℂ (E _) (E _) at h
  simpa using h

/-- Pullback of a modular ribbon structure to the orthonormal realization. -/
theorem isModular (r : RibbonStructure A.Space) (h : r.IsModular ℂ) : (ribbon A r).IsModular ℂ := by
  classical
  letI : Finite (SimpleClass A.Space) := FiniteAbelianCategory.finite_simples (k := ℂ)
  letI : Finite (SimpleClass (Recoupled A)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  letI := Fintype.ofFinite (SimpleClass A.Space)
  letI := Fintype.ofFinite (SimpleClass (Recoupled A))
  change ((ribbon A r).sMatrix ℂ).det ≠ 0
  let e := numbering A (Equiv.refl (SimpleClass A.Space))
  rw [← Matrix.det_submatrix_equiv_self e, sMatrix_numbered]
  exact h

end CatLib.GradedHilbert.Recoupled
