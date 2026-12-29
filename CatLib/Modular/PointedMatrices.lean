/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:54:34 +08:00
-/
module

public import CatLib.Modular.JointRealization
public import CatLib.Modular.PointedRealization
import CatLib.GroupTheory.PreMetricReindex
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic

/-! # A pointed realization test for raw matrices

There is no input based ring or even a prescribed group structure on
the labels. A certificate consists entirely of a finite abelian group
law, a metric form and a sign character. It tests the two matrices
against one common choice of these data.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory AbelianThreeCocycle AbelianThreeCocycle.RibbonModel
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] {u : I} {S : Matrix I I ℂ} {T : I → ℂ}

/-- A numerical certificate on a given group of labels constructs
a modular category whose two matrices are exactly the input pair. -/
theorem jointRealizable_of_metric [CommGroup I] (Q : PreMetricForm ℂ I)
    (χ : I →* ℂˣ) (hu : u = 1) (hm : Q.IsMetric) (hχ : ∀ i, χ i ^ 2 = 1)
    (hs : ∀ i j, S i j = (χ i : ℂ) * χ j * Q.pointedS i j)
    (ht : ∀ i, T i = ((χ i : ℂ) * Q.q i)⁻¹) :
    JointRealizable u S T := by
  let e : Shrink.{0} I ≃* I := Shrink.mulEquiv
  let := Fintype.ofEquiv I e.toEquiv.symm
  let ψ := χ.comp e.toMonoidHom
  have hψ (i) : ψ i ^ 2 = 1 := hχ (e i)
  obtain ⟨v,_,m,h₁,s,t⟩ :=
    (Q.reindex e).exists_signed_model ((Q.isMetric_reindex_iff e).mpr hm) ψ hψ
  let := BraidedFusionCategory.ofExisting ℂ (RibbonModel v)
  apply (JointRealizable.reindex_iff e.toEquiv).mp
  refine ⟨RibbonModel v, inferInstance, inferInstance, signedRibbon v ψ hψ, labels v,
    m, ?_, ?_, ?_⟩
  · change labels v (e.symm u) = _
    rw [hu,map_one,h₁]
  · intro i j
    rw [s, Q.reindex_pointedS, Matrix.submatrix_apply, hs]
    rfl
  · intro i
    rw [t, Function.comp_apply, ht, inv_inv]
    rfl

/-- A finite abelian group law and a signed metric form on the given
labels, with both raw matrices prescribed. -/
def PointedEntries (u : I) (S : Matrix I I ℂ) (T : I → ℂ) : Prop :=
  ∃ (_ : CommGroup I) (Q : PreMetricForm ℂ I) (χ : I →* ℂˣ),
    u = 1 ∧ Q.IsMetric ∧ (∀ i, χ i ^ 2 = 1) ∧
    (∀ i j, S i j = (χ i : ℂ) * χ j * Q.pointedS i j) ∧
    ∀ i, T i = ((χ i : ℂ) * Q.q i)⁻¹

/-- Complete recognition on raw pointed matrices. The left side has no
hypotheses about fusion coefficients or projective relations. -/
theorem jointRealizable_pointed_iff :
    (JointRealizable u S T ∧ ∀ i, S u i ^ 2 = 1) ↔
      PointedEntries u S T := by
  classical
  constructor
  · rintro ⟨r,hd⟩
    obtain ⟨D,rfl,rfl,hT,_⟩ := (jointRealizable_iff u S T).mp r
    have hp := D.pointed_iff_dim_sq.mpr hd
    let := hp.labelCommGroup D.vacuum_basis
    let h : ∀ i j : I, D.based.basis (i*j) = D.based.basis i * D.based.basis j :=
      hp.basis_product
    refine ⟨inferInstance, D.pointedForm h, D.dimensionSign h, rfl,
      D.pointedForm_isMetric h, D.dimensionSign_sq h, D.pointedForm_sMatrix h, ?_⟩
    intro i
    change T i = ((D.dimensionSign h i : ℂ) *
      ((D.dimensionSign h i * (D.T i)⁻¹ : ℂˣ) : ℂ))⁻¹
    rw [← Units.val_mul, ← mul_assoc, ← pow_two, D.dimensionSign_sq h, one_mul,
      Units.val_inv_eq_inv_val, inv_inv, hT]
  · rintro ⟨_,Q,χ,hu,hm,hχ,hs,ht⟩
    refine ⟨jointRealizable_of_metric Q χ hu hm hχ hs ht, fun i => ?_⟩
    have p : polarization Q.q 1 i = 1 :=
      (MonoidHom.mk' (fun a => polarization Q.q a i) (fun a b => Q.polar_mul a b i)).map_one
    rw [hs, hu, map_one, Units.val_one, one_mul, PreMetricForm.pointedS, p, Units.val_one,
      mul_one, ← Units.val_pow_eq_pow_val, hχ, Units.val_one]

end CatLib.ModularDatum
