/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:03:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Coefficients
public import CatLib.HopfAlgebra.SemisimpleInvolutive
public import CatLib.NumberTheory.ComplexFieldEmbedding

/-! # Larson–Radford involutivity over every characteristic-zero field

The structure constants and a normalized integral lie in a countable subfield.
The smaller Hopf algebra is semisimple by Maschke. It embeds after base change
in the complex case of the theorem, and the squared-antipode equality then holds
on a basis of the original algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open Module Coalgebra HopfAlgebra ScalarDescent
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k H : Type*) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- EGNO 9.6.7 (Larson–Radford). Over any characteristic-zero field the
antipode of a finite-dimensional semisimple Hopf algebra is involutory. -/
theorem antipode_sq_eq_one : antipode k (A := H) ^ 2 = 1 := by
  classical
  let b := Module.finBasis k H
  obtain ⟨t,ht,norm⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  obtain ⟨E,_,small,d,mem⟩ := exists_field_of_definition b t
  obtain ⟨embedding⟩ := exists_complex_ringHom_of_countable E
  let := embedding.toAlgebra
  let := d.hopf
  let : FiniteDimensional E d.algebra := Module.Finite.of_basis d.model.source
  let u : d.algebra := ⟨t,mem⟩
  have un : (Bialgebra.counitAlgHom E d.algebra) u = 1 := by
    apply (algebraMap E k).injective
    exact (d.counit_eq u).trans (norm.trans (map_one _).symm)
  have unz : u ≠ 0 := fun h => zero_ne_one (by simpa only [h,map_zero] using un)
  have integral : u ∈ leftIntegrals (Bialgebra.counitAlgHom E d.algebra) := by
    intro x
    apply Subtype.ext
    change (x : H) * t = counit (R := E) x • t
    rw [ht (x : H), ← algebraMap_smul k (counit (R := E) x) t,d.counit_eq]
    rfl
  let : IsSemisimpleRing d.algebra :=
    ((QuasiBialgebra.ofBialgebra_isQuasiHopf E d.algebra).semisimple_iff_counit_ne_zero
      integral unz).mpr (un ▸ one_ne_zero)
  have inv := antipode_sq_eq_one_of_complexAlgebra E d.algebra
  apply b.ext
  intro i
  let x := d.model.source i
  have eq := congrArg ((↑) : d.algebra → H) (LinearMap.congr_fun inv x)
  change ((antipode E (antipode E x) : d.algebra) : H) = ↑x at eq
  rw [d.antipode_eq,d.antipode_eq] at eq
  change antipode k (antipode k (b i)) = b i
  simpa only [show (x : H) = b i from d.model.basis_eq i] using eq

/-- The trace computation of EGNO 9.6.8 over the original field. -/
theorem trace_antipode_sq_eq_finrank :
    LinearMap.trace k H (antipode k ^ 2) = (finrank k H : k) := by
  rw [antipode_sq_eq_one k H,LinearMap.trace_one]

end CatLib.IntegralPairing
