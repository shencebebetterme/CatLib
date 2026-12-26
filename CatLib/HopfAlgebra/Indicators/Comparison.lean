/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:42:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Contraction

/-! # The indicator of H-mod is the Kashina–Montgomery–Ng indicator -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid repFiniteTensor

variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)}
  (a : Center.forget _ ⊣ I) (D : FiniteModuleRep k H)

variable (d : D.V ≃ₗ[k] k) [IsAlgClosed k] (h : IsTensorInvertible D) (v : Normalization k a D)

/-- The categorical power acts on every module by the ordinary Sweedler power. -/
theorem sweedler_apply (n : ℕ) (X : FiniteModuleRep k H) (x : X.V) :
    ((sweedlerTransform k a h v.invariant n).app X).hom.hom x =
      X.ρ (power k H (n+1) (element k H a D d v)) x ⊗ₜ[k] d.symm 1 := by
  exact (contract_apply k H X (word X n (𝟙_ _)) a D d h v
    (shift n ((λ_ X).hom ≫ (ρ_ X).inv)) x).trans (by rw [operator_power])

theorem coord_power (n : ℕ) :
    coord k H a D d ((sweedlerPower k a h v.invariant n).hom.hom (1 : k)) =
      power k H (n+1) (element k H a D d v) := by
  have e := transform_apply k H a D d (sweedlerPower k a h v.invariant n) (regular k H) (1 : H)
  rw [sweedlerPower_spec] at e
  have w := e.symm.trans (sweedler_apply k H a D d h v n (regular k H) (1 : H))
  simpa using congrArg (fun t => TensorProduct.rid k H (d.toLinearMap.lTensor H t)) w

variable (hD : IsDistinguishedObject D)

/-- Shimizu, Theorem 6.3. The indicator of H-mod is the trace of the
antipode composed with the preceding convolution power of the identity. -/
theorem indicator_eq_trace (n : ℕ) :
    indicator k a hD ⟨n+1, Nat.succ_pos n⟩ = traceIndicator k H n := by
  let w := Classical.choice (exists_normalization k a hD)
  let c := Classical.choice (line k H D (hD.isTensorInvertible k))
  rw [indicator_eq k a hD w, traceIndicator_eq k H (invariant k H a D c w)
    (coinvariant k H a D c w) (normalized k H a D c w),
    ← coord_power k H a D c (hD.isTensorInvertible k) w, functional_coord]
  have e := congrArg (fun g => (FiniteModuleRep.Hom.hom g).hom (1 : k)) (value_spec k a hD w n)
  exact (mul_one _).symm.trans e

end CatLib.HopfIndicator
