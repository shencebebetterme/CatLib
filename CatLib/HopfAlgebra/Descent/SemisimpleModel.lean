/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:24:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.CoefficientRing
public import CatLib.HopfAlgebra.QuasiRep.Hopf
public import CatLib.HopfAlgebra.QuasiRep.Maschke

/-! # A Hopf model all of whose specializations are semisimple

Spread out a normalized integral together with the structure maps. Its
defining equalities survive arbitrary specialization of the coefficient
ring to a field, so Maschke's criterion applies to every such fiber.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k R A H ι : Type*} [Field k] [CommRing R] [Ring A] [HopfAlgebra R A]
  [Ring H] [HopfAlgebra k H]

/-- Version of the integral criterion for specialization from a ring. -/
theorem semisimple_specialization (K : Type*) [Field K] [Algebra R K] [FiniteDimensional K (K ⊗[R] A)]
    (t : A) (ht : ∀ x, x * t = counit (R := R) x • t) (hn : counit (R := R) t = 1) :
    IsSemisimpleRing (K ⊗[R] A) := by
  let ε := Bialgebra.counitAlgHom K (K ⊗[R] A)
  have norm : ε (1 ⊗ₜ[R] t) = 1 := by
    change counit (R := R) t • (1 : K) = 1
    rw [hn, one_smul]
  have nz : (1 : K) ⊗ₜ[R] t ≠ 0 := fun hz => by simp [hz] at norm
  have hi : 1 ⊗ₜ[R] t ∈ leftIntegrals ε := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp [add_mul, add_smul, hx, hy]
    | tmul a x =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ht x]
      change a ⊗ₜ[R] (counit (R := R) x • t) = (counit (R := R) x • a) • (1 ⊗ₜ[R] t)
      rw [← TensorProduct.smul_tmul]
      simp [TensorProduct.smul_tmul']
  exact ((QuasiBialgebra.ofBialgebra_isQuasiHopf K (K ⊗[R] A)).semisimple_iff_counit_ne_zero
    hi nz).mpr (show ε (1 ⊗ₜ[R] t) ≠ 0 by rw [norm]; exact one_ne_zero)

/-- Keep the integral itself in the chosen form. -/
theorem DefinedOver.lift_integral [Algebra R k] [IsDomain R] [IsTorsionFree R k]
    [Algebra R H] [IsScalarTower R k H] {b : Basis ι k H} (d : DefinedOver R b)
    {t : H} (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
    (hn : (Bialgebra.counitAlgHom k H) t = 1) (hm : t ∈ Submodule.span R (Set.range b)) :
    letI := d.hopf
    ∃ u : d.algebra, (∀ x, x * u = counit (R := R) x • u) ∧ counit (R := R) u = 1 := by
  let := d.hopf
  let u : d.algebra := ⟨t, hm⟩
  refine ⟨u, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change (x : H) * t = counit (R := R) x • t
    rw [ht (x : H), ← algebraMap_smul k (counit (R := R) x) t, d.counit_eq]
    rfl
  · apply FaithfulSMul.algebraMap_injective R k
    exact (d.counit_eq u).trans (hn.trans (map_one _).symm)

/-- The coefficient ring can be taken of finite type over any prescribed subfield. -/
theorem exists_semisimple_model [IsSemisimpleRing H] [Finite ι] (b : Basis ι k H)
    (K : Type*) [Field K] [Algebra K k] :
    ∃ S : Subalgebra K k, Algebra.FiniteType K S ∧ ∃ d : DefinedOver S b,
      letI := d.hopf
      ∃ t : d.algebra, (∀ x, x * t = counit (R := S) x • t) ∧ counit (R := S) t = 1 := by
  obtain ⟨t, ht, hn⟩ := exists_normalized_leftIntegral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  obtain ⟨S, ft, d, hm⟩ := exists_coefficient_ring b K t
  exact ⟨S, ft, d, d.lift_integral ht hn hm⟩

end CatLib.ScalarDescent
