/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:32:23 +08:00
-/
module

public import CatLib.Classification.RankFour.SPrimeClasses
public import CatLib.FusionCategory.FSymbol.Conjugate
public import CatLib.FusionCategory.Grothendieck.UnitaryRecognition

/-! # Conjugate pairs for the S′ fusion rule -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.SPrime
open CategoryTheory TensorCategory FusionTable
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- Complex conjugation on the four associators conjugates the phase
detected on the one-dimensional cubic block. -/
theorem value_conjugate (P : Realization ℂ laws) :
    value (P.conjugate starRingAut) = conj (value P) := by
  let R : Presentation P.C := (presentation P.labels P.table_eq).choose
  let z : Phase := ⟨conj R.parameter.val, by rw [← map_pow,R.parameter.property]; simp⟩
  let Q : Presentation (P.conjugate starRingAut).C :=
    ⟨R.basis.conjugate starRingAut,R.unit,R.unital.conjugate starRingAut,
      R.generates.conjugate starRingAut,z,by
      funext a b c d x y
      change (starRingAut (R := ℂ)) (R.basis.fSymbol a b c d x y) = _
      rw [R.assoc]
      simp [Symbols.symbol,Symbols.Cycl.eval,z]⟩
  let S := (presentation (P.conjugate starRingAut).labels
    (P.conjugate starRingAut).table_eq).choose
  exact congrArg Subtype.val ((Presentation.tensor_iff S Q).mp (S.tensor S rfl))

theorem not_equivalent_conjugate (P : Realization ℂ laws) :
    ¬ IsTensorEquivalent ℂ P.C (P.conjugate starRingAut).C := by
  intro h
  have e : value P = value (P.conjugate starRingAut) :=
    congrArg Subtype.val ((tensor_iff _ _ _ _).mp h)
  rw [value_conjugate] at e
  have p : value P ^ 4 = -1 := (parameter P.labels P.table_eq).property
  have u := Complex.inv_eq_conj ((primitive_iff.mpr p).norm'_eq_one (by decide))
  have t : value P ^ 2 = 1 := by
    rw [sq, show value P * value P = value P * (value P)⁻¹ by rw [u, ← e]]
    exact mul_inv_cancel₀ (by intro v; rw [v] at p; norm_num at p)
  rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,t] at p
  norm_num at p

end CatLib.RankFour.SPrime
