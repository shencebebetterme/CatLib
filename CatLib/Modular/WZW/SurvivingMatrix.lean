/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:49:55 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterSeparation
public import CatLib.Modular.WZW.LongestLoop
public import CatLib.Modular.WZW.LongestProjection

/-! # Nondegeneracy of the Hopf pairing on surviving alcove lines

The actual character table is invertible. A probe of dimension zero
vanishes at every evaluation point of nonzero dimension by symmetry of
the Hopf pairing. Hence restriction to the surviving labels preserves
independence of the corresponding columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem weighted_principal {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℂ) (d : J → ℂ) (hu : IsUnit M)
    (hs : ∀ i j, d i * M j i = d j * M i j) :
    IsUnit (Matrix.of fun i j : {x // d x ≠ 0} => d i.val * M j.val i.val) := by
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  let f := fun i : {x // d x ≠ 0} => c i * d i.val
  have he : ∑ i, f i • M.col i.val = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f, mul_assoc,
      Matrix.col_apply]
    by_cases hj : d j = 0
    · simp only [hs _ j, hj, zero_mul, mul_zero, Finset.sum_const_zero]
    · have e := congrFun hc ⟨j,hj⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        Matrix.of_apply] using e
  have hi := (Matrix.linearIndependent_col_iff_isUnit.mpr hu).comp
    (fun i : {x // d x ≠ 0} => i.val) Subtype.val_injective
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hi f he i)).resolve_right i.property

variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

/-- Labels whose chosen simple module survives in the pivotal trace quotient. -/
abbrev Survivor := {a : Weight t k // h.dimension a ≠ 0}

/-- The unscaled Hopf pairing of the surviving labelled lines. -/
def survivingMatrix : Matrix h.Survivor h.Survivor ℂ :=
  Matrix.of fun a b => h.dimension a.val * b.val.actualCharacter a.val

theorem survivingMatrix_isUnit : IsUnit h.survivingMatrix :=
  weighted_principal (t.actualCharacterMatrix k) h.dimension
    (t.actualCharacterMatrix_isUnit k) h.hopfLink_symm

theorem actualHopfMatrix_isUnit (hn : ∀ a, h.dimension a ≠ 0) :
    IsUnit (Matrix.of fun a b : Weight t k => h.dimension a * b.actualCharacter a) := by
  let e : Weight t k ≃ h.Survivor :=
    ⟨fun a => ⟨a,hn a⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  change IsUnit (h.survivingMatrix.submatrix e e)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h.survivingMatrix_isUnit

def survivingVacuum : h.Survivor :=
  ⟨Weight.vacuum t k, h.minuscule_ne_zero _ (by intro i; simp)⟩

abbrev survivingLine (a : h.Survivor) := h.projected a.val a.property

def survivingClasses : h.Survivor ↪ SimpleClass h.AmbientQuotient :=
  h.projectedLabels (Function.Embedding.subtype _) fun a => a.property

theorem surviving_hopfLink (a b : h.Survivor) :
    (h.projectedRibbon.trace (doubleBraiding (h.survivingLine a) (h.survivingLine b)).hom).asHom =
      h.survivingMatrix a b • 𝟙 (𝟙_ h.AmbientQuotient) :=
  (h.projected_hopfLink_iff _ _ a.property b.property _).mpr (h.hopfLink_actual a.val b.val)

end CatLib.WZW.DynkinType.LongestAction
