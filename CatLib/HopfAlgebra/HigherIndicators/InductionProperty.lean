/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:29:57 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Induction

/-! # Induction adjunction and the third indicator formula -/

@[expose] public section
noncomputable section
namespace CatLib.HigherIndicator
open HopfAlgebra Coalgebra WithConv QuantumDouble IntegralPairing Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "N" => finrank k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "S" => antipode k (A := H)
local notation "I₀" => integral k H
set_option maxHeartbeats 700000

variable {V : Type*} [AddCommGroup V] [Module k V] (π : H →ₐ[k] End k V)
local notation "T" => Units.val (canonical k H)
local notation "L" => Algebra.lmul k (D)
local notation "P" => HopfIndicator.power k H
attribute [local instance] dualFinite

open HopfExponent HopfExponent.Det
local notation "B" => reconstructed k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (quasitriangular k H))
local notation "J" => ofAlgebra k H
local notation "s" => (antipode k (A := reconstructed k H)) ∘ₗ AlgHom.toLinearMap (ofDual k H)
local notation "E" => code k H
local notation "W" => V ⊗[k] D
local notation "R" => pair π (L)

local notation "o" => orbit k π
local notation "ρ" => induced k π

/-- Frobenius reciprocity in universal arrow form. -/
theorem induction_property {Y : Type*} [AddCommGroup Y] [Module k Y]
    (σ : (B) →ₐ[k] End k Y) (f : V →ₗ[k] Y)
    (hf : ∀ x v, f (π x v) = σ ((J) x) (f v)) :
    ∃! g : (W) →ₗ[k] Y, (∀ a w, g ((ρ) a w) = σ a (g w)) ∧
      ∀ v, g (v ⊗ₜ[k] 1) = f v := by
  let g := TensorProduct.lift ((LinearMap.lcomp k Y f) ∘ₗ σ.toLinearMap ∘ₗ (s)).flip
  have val (a : B) (v : V) : g ((o) a v) = σ a (f v) := by
    obtain ⟨z,rfl⟩ := (E).surjective a
    induction z with
    | add z w hz hw => simp only [map_add,LinearMap.add_apply,hz,hw]
    | tmul x p =>
      rw [orbit_code,code_tmul,map_mul,Module.End.mul_apply,← hf]
      rfl
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro a w
    induction w with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul v p =>
      rw [← orbit_dual k π,induced_orbit,val,val,map_mul]
      rfl
  · intro v
    rw [← orbit_one k π,val,map_one,Module.End.one_apply]
  · rintro g' ⟨hg,eg⟩
    apply TensorProduct.ext'
    intro v p
    have e : (ρ) ((s) p) (v ⊗ₜ[k] 1) = v ⊗ₜ[k] p := by
      rw [← orbit_one k π,induced_orbit,mul_one,orbit_dual]
    exact (congrArg g' e.symm).trans ((hg _ _).trans (by rw [eg]; rfl))

/-- A central element of the double acts by the tensor of ordinary
actions in the antipode coordinates. -/
theorem induced_central (a : B) (ha : ∀ c, c*a = a*c) :
    (ρ) a = (R) ((E).symm a) := by
  apply TensorProduct.ext'
  intro v p
  have e : a * (s) p = (E) ((E).symm a * (1 ⊗ₜ[k] p)) := by
    rw [code_mul_tmul,LinearEquiv.apply_symm_apply,map_one (J),mul_one,← ha]
    rfl
  rw [induced,AlgHom.ofLinearMap_apply,operator_tmul,e]
  change (R) ((E).symm ((E) _)) (v ⊗ₜ[k] 1) = _
  rw [LinearEquiv.symm_apply_apply,map_mul,Module.End.mul_apply,pair_tmul,
    TensorProduct.map_tmul,map_one π,Module.End.one_apply]
  change (R) _ (v ⊗ₜ[k] (p * 1)) = _
  rw [mul_one]

variable [CharZero k] [IsSemisimpleRing H]

theorem drinfeld_action : (ρ) (U) = action k π := by
  rw [induced_central k π _ (drinfeld_central k H (antipode_sq_eq_one k H)),
    ← code_canonical,LinearEquiv.symm_apply_apply]
  rfl

/-- KSZ Corollary 6.4. -/
theorem third [FiniteDimensional k V] (m : ℕ) :
    LinearMap.trace k (W) ((ρ) ((U)^m)) = ((N) : k) * indicator k π m := by
  rw [map_pow,drinfeld_action,second]

end CatLib.HigherIndicator
