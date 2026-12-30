/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:52:42 +08:00
-/
module

public import CatLib.Modular.DatumReindex

/-! # Joint realization of a prescribed S-matrix and diagonal

Over an algebraically closed field of characteristic zero, the
input matrices need not come with a based ring, projective relations,
nonsingularity or even nonzero diagonal entries. A realization supplies
all of these. The unnormalized convention is the same as for
`ModularDatum`, with inverse twists on the diagonal of T.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe v
variable {I J : Type*} {k : Type v} [Field k]

/-- Joint realization of raw matrices on a single set of simple labels.
Here `T` denotes the diagonal vector of the second matrix. -/
def JointRealizable (u : I) (S : Matrix I I k) (T : I → k) : Prop :=
  ∃ (C : Type (v+1)) (_ : Category.{v} C) (_ : BraidedFusionCategory k C)
    (r : RibbonStructure C) (e : I ≃ SimpleClass C),
    r.IsModular k ∧ e u = fusionUnitClass k ∧
    (∀ i j, r.sMatrix k (e i) (e j) = S i j) ∧
    ∀ i, twistScalar k r (e i) = (T i)⁻¹

namespace JointRealizable
variable {u : I} {S : Matrix I I k} {T : I → k}

/-- The same permutation must be used on both matrices. -/
theorem reindex (h : JointRealizable u S T) (e : J ≃ I) :
    JointRealizable (e.symm u) (S.submatrix e e) (T ∘ e) := by
  obtain ⟨C,c,b,r,f,m,h₀,hs,ht⟩ := h
  refine ⟨C,c,b,r,e.trans f,m,?_,fun i j => hs _ _,fun i => ht _⟩
  simpa using h₀

theorem reindex_iff (e : J ≃ I) :
    JointRealizable (e.symm u) (S.submatrix e e) (T ∘ e) ↔ JointRealizable u S T := by
  refine ⟨fun h => ?_, fun h => h.reindex e⟩
  simpa [Function.comp_def, show S.submatrix (fun i => i) (fun i => i) = S from rfl] using h.reindex e.symm

theorem diagonal_ne_zero [IsAlgClosed k] (h : JointRealizable u S T) (i : I) : T i ≠ 0 := by
  obtain ⟨C,c,b,r,f,m,h₀,hs,ht⟩ := h
  have nz : twistScalar k r (f i) ≠ 0 := (Vafa.twistUnit k r (f i)).ne_zero
  intro hi
  rw [ht, hi, inv_zero] at nz
  exact nz rfl

end JointRealizable

variable [Fintype I] [DecidableEq I] [IsAlgClosed k] [CharZero k]

/-- For a bundled datum the raw matrix and integral notions coincide. -/
theorem realizable_iff_joint (D : ModularDatum k I) :
    D.IsRealizable ↔ JointRealizable D.vacuum D.S (fun i => (D.T i : k)) := by
  constructor
  · rintro ⟨C,c,b,⟨Q⟩⟩
    refine ⟨C,c,b,Q.ribbon,Q.indices,Q.modular,ModularDimension.vacuum_label Q,Q.sMatrix_eq,?_⟩
    intro i
    rw [Q.twistScalar_eq, Units.val_inv_eq_inv_val]
  · rintro ⟨C,c,b,r,f,_,hu,hs,ht⟩
    exact ⟨C,c,b,⟨D.categorificationOfMatrices r f hu hs
      (fun i => (ht i).trans (Units.val_inv_eq_inv_val _).symm)⟩⟩

/-- A realization of raw matrices produces a full integral modular datum
with the original labels. This allows tests on abstract data to reject
a proposed pair without taking its row ring as an input. -/
theorem jointRealizable_iff (u : I) (S : Matrix I I k) (T : I → k) :
    JointRealizable u S T ↔
      ∃ D : ModularDatum k I, D.vacuum = u ∧ D.S = S ∧
        (∀ i, (D.T i : k) = T i) ∧ D.IsRealizable := by
  classical
  constructor
  · rintro ⟨C,c,b,r,e,m,hu,hs,ht⟩
    let := Fintype.ofEquiv I e
    let D := modularDatumOfRibbon k r m
    refine ⟨D.reindex e, e.symm_apply_eq.mpr hu.symm, Matrix.ext hs, ?_, ?_⟩
    · intro i
      change ((Vafa.twistUnit k r (e i))⁻¹ : kˣ).val = T i
      rw [Units.val_inv_eq_inv_val]
      change (twistScalar k r (e i))⁻¹ = _
      rw [ht, inv_inv]
    · exact ⟨C,c,b,⟨(categorificationOfRibbon k r m).reindex e⟩⟩
  · rintro ⟨D,rfl,rfl,hT,h⟩
    rw [← funext hT]
    exact D.realizable_iff_joint.mp h

end CatLib.ModularDatum
