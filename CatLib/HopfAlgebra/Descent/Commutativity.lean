/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:36:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.Coefficients
public import CatLib.HopfAlgebra.IntegralPairingBaseChange
public import CatLib.NumberTheory.ComplexFieldEmbedding
public import Mathlib.RingTheory.Flat.Basic

/-! # Descent of commutativity of semisimple Hopf algebras

A normalized integral is included among the coefficients of the model.
This preserves semisimplicity both in the model and after base change
to the complex numbers. A dimension-dependent commutativity theorem over
ℂ therefore holds over any characteristic-zero field.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type u) (H : Type v) [Field k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

theorem commute_of_complex (h : ∀ (A : Type v) [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] [IsSemisimpleRing A], finrank ℂ A = finrank k H → ∀ x y : A, Commute x y)
    (x y : H) : Commute x y := by
  classical
  let b := Module.finBasis k H
  obtain ⟨t,ht,norm⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  obtain ⟨E,_,_,d,mem⟩ := exists_field_of_definition b t
  obtain ⟨embedding⟩ := exists_complex_ringHom_of_countable E
  let := embedding.toAlgebra
  let := d.hopf
  let : FiniteDimensional E d.algebra := Module.Finite.of_basis d.model.source
  let u : d.algebra := ⟨t,mem⟩
  have normE : (Bialgebra.counitAlgHom E d.algebra) u = 1 := by
    apply (algebraMap E k).injective
    exact (d.counit_eq u).trans (norm.trans (map_one _).symm)
  have nz : u ≠ 0 := fun eq => zero_ne_one (by simpa only [eq,map_zero] using normE)
  have intE : u ∈ leftIntegrals (Bialgebra.counitAlgHom E d.algebra) := by
    intro a
    apply Subtype.ext
    change (a : H) * t = counit (R := E) a • t
    rw [ht (a : H), ← algebraMap_smul k (counit (R := E) a) t,d.counit_eq]
    rfl
  let : IsSemisimpleRing d.algebra :=
    ((QuasiBialgebra.ofBialgebra_isQuasiHopf E d.algebra).semisimple_iff_counit_ne_zero
      intE nz).mpr (normE ▸ one_ne_zero)
  let := IntegralPairing.isSemisimpleRing_baseChange E ℂ d.algebra
  have dim : finrank ℂ (ℂ ⊗[E] d.algebra) = finrank k H := by
    rw [Module.finrank_baseChange,Module.finrank_eq_card_basis d.model.source,Fintype.card_fin]
  have coord (i j) : Commute (b i) (b j) := by
    let a := d.model.source i
    let c := d.model.source j
    have comm := h _ dim ((1 : ℂ) ⊗ₜ[E] a) (1 ⊗ₜ[E] c)
    have eq : a*c = c*a := by
      apply Module.Flat.tensorProduct_mk_injective E d.algebra ℂ
      simpa only [TensorProduct.mk_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul] using comm.eq
    change b i * b j = b j * b i
    simpa only [Subalgebra.coe_mul,show (a : H) = b i from d.model.basis_eq i,
      show (c : H) = b j from d.model.basis_eq j] using congrArg ((↑) : d.algebra → H) eq
  rw [← b.sum_repr x, ← b.sum_repr y]
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact ((coord i j).smul_left _).smul_right _

end CatLib.ScalarDescent

