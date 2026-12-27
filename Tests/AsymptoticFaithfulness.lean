/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:48:53 +08:00
-/
import CatLib.Models.SlTwo.TorusParameter
import CatLib.Models.SlTwo.AsymptoticFaithfulness

/-! # Specialization and torus detection -/

open Matrix CatLib SlTwo SU2
open scoped MatrixGroups LaurentPolynomial Classical
attribute [local instance] CatLib.SlTwo.SU2.torusLabels

example : orderOf (torusAction 2 ModularGroup.T) = 16 := translation_order 2 (by decide)

example : orderOf (torusAction 5 ModularGroup.T) = 28 := translation_order 5 (by decide)

example (k : ℕ) : torusAction k (-1) = 1 := by
  apply torusAction_center
  rw [Subgroup.mem_center_iff]
  intro g
  simp

example : ∃ n : ℕ, ∀ k ≥ n, torusAction k ModularGroup.S ≠ 1 := by
  apply torusAction_eventually
  intro h
  have e := Subgroup.mem_center_iff.mp h ModularGroup.T
  exact (by decide : ModularGroup.T * ModularGroup.S ≠ ModularGroup.S * ModularGroup.T) e

example {P : ℂ[T;T⁻¹]} (hp : P ≠ 0) :
    ∃ n : ℕ, ∀ k ≥ n, LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (-(Circle.toUnits (Circle.exp (Real.pi / (2 * k))))) P ≠ 0 := by
  obtain ⟨n,hn⟩ := (LaurentPolynomial.eventually_eval₂_ne_zero hp).isPrimitiveRoot
  exact ⟨n+1,fun k hk => hn (4*k) (by omega) _ (Bracket.isPrimitiveRoot_neg_toUnits_exp (by omega))⟩

example (k : ℕ) : torusAt (IsPrimitiveRoot.coe_units_iff.mp (primitive_referenceRoot k)) =
    torusAction k := by
  rw [torusAt_eq _ (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) rfl]
  change (ProjGenLinGroup.map (RingHom.id ℂ)).comp _ = _
  rw [ProjGenLinGroup.map_id, MonoidHom.id_comp]

example {A : ℂˣ} (hA : IsPrimitiveRoot A 16) :
    torusAt (k := 2) hA ModularGroup.T ≠ 1 := by
  rw [Ne,torusAt_kernel,← orderOf_eq_one_iff,translation_order 2 (by decide)]
  decide

#print axioms Module.End.eq_one_of_finite_order_congruent
#print axioms ProjectiveRep.HasSeparatedPairings.eventually_detected_local
#print axioms ProjectiveRep.HasSeparatedPairings.asymptotic_faithfulness
#print axioms CongruenceProjection.translation_order_dvd
#print axioms CongruenceProjection.exists_translation_bound
#print axioms FusionCenter.ribbon_projective_detects
#print axioms SlTwo.SU2.twistLevel_eq
#print axioms SlTwo.SU2.torusAction_eventually
#print axioms SlTwo.SU2.torusAction_kernel
#print axioms SlTwo.SU2.torusAt_translation
#print axioms SlTwo.SU2.torusAt_common_kernel
