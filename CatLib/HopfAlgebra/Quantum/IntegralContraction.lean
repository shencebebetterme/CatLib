/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:14:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Factorizability
public import CatLib.HopfAlgebra.SemisimpleFinite
public import CatLib.HopfAlgebra.IntegralPairingNakayama

/-! # The two actions on Radford’s integral isomorphism
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra Module
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "B" => H ⊗[k] H
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "S" => antipode k (A := H)
open WithConv IntegralPairing
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "Φ" => fun t => firstLeg (comul (R := k) t)
variable {t : H}

/-- The right-handed counterpart of `integral_comul_slide`. -/
theorem right_integral_comul_slide (ht : t ∈ rightIntegrals (ε)) (x : H) :
    (Δ) t * (1 ⊗ₜ[k] (S) x) = (Δ) t * (x ⊗ₜ[k] 1) := by
  let i : H →ₐ[k] B := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] B := Algebra.TensorProduct.includeRight
  let u := toConv (j.toLinearMap.comp (S))
  let a := toConv i.toLinearMap
  let b := toConv j.toLinearMap
  let d := toConv (Δ).toLinearMap
  have prod : a * b = d := by
    apply WithConv.ext
    apply LinearMap.ext
    intro y
    rw [← show (a * b) y = (a*b).ofConv y from rfl, (ℛ k y).convMul_apply]
    change ∑ r ∈ (ℛ k y).index, ((ℛ k y).left r ⊗ₜ[k] (1 : H)) *
      ((1 : H) ⊗ₜ[k] (ℛ k y).right r) = comul (R := k) y
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, (ℛ k y).eq]
  have cancel : b * u = 1 := by
    apply WithConv.ext
    have h := LinearMap.algHom_comp_convMul_distrib j
      (toConv LinearMap.id) (toConv (antipode k (A := H)))
    rw [LinearMap.id_mul_antipode, LinearMap.algHom_comp_convOne] at h
    exact h.symm
  have hd : d * u = a := by rw [← prod, mul_assoc, cancel, mul_one]
  have h (y : H) : (Δ) t * d y = (Δ) t * (1 : WithConv (H →ₗ[k] B)) y := by
    change (Δ) t * (Δ) y = (Δ) t * algebraMap k (B) (counit y)
    rw [← map_mul, ht y, map_smul, Algebra.smul_def, Algebra.commutes]
    rfl
  change (Δ) t * u x = (Δ) t * a x
  rw [← hd]
  conv_lhs => rw [← one_mul u]
  rw [(ℛ k x).convMul_apply, (ℛ k x).convMul_apply, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, ← mul_assoc, h]

theorem integral_bijective [FiniteDimensional k H] (ht : t ∈ leftIntegrals (ε)) (nt : t ≠ 0) :
    Function.Bijective ((Φ) t) := by
  let r := ℛ k t
  have e : firstLeg ((σ) ((Δ) t)) = contraction k H r := by
    ext φ
    change firstLeg ((σ) (comul (R := k) t)) φ = _
    rw [← r.eq, map_sum, map_sum, LinearMap.sum_apply, contraction_apply]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [show (Φ) t = firstLeg ((σ) ((σ) ((Δ) t))) from (congrArg firstLeg ((σ).symm_apply_apply ((Δ) t))).symm]
  apply firstLeg_bijective
  rw [e]
  exact (contraction_bijective k H ht nt r).2

theorem integral_counit (t : H) : (Φ) t (counit (R := k)) = t := by
  have h (z : H ⊗[k] H) : firstLeg z (counit (R := k)) = counitFirst z := by
    induction z with
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  exact (h _).trans (counitFirst_comul t)

theorem integral_left (ht : t ∈ leftIntegrals (ε)) (a : H) (φ : Dual k H) :
    (Φ) t (φ.comp (LinearMap.mulLeft k ((S) a))) = a * (Φ) t φ := by
  have l (z : B) : firstLeg z (φ.comp (LinearMap.mulLeft k ((S) a))) =
      firstLeg (((S) a ⊗ₜ[k] (1 : H)) * z) φ := by
    induction z with
    | tmul u v => simp
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, mul_add, hz, hw]
  have r (z : B) : firstLeg (((1 : H) ⊗ₜ[k] a) * z) φ = a * firstLeg z φ := by
    induction z with
    | tmul u v => simp
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, mul_add, hz, hw]
  exact (l _).trans (by rw [integral_comul_slide ht, r])

theorem integral_right (ht : t ∈ rightIntegrals (ε)) (a : H) (φ : Dual k H) :
    (Φ) t (φ.comp (LinearMap.mulRight k a)) = (Φ) t φ * (S) a := by
  have l (z : B) : firstLeg z (φ.comp (LinearMap.mulRight k a)) =
      firstLeg (z * (a ⊗ₜ[k] (1 : H))) φ := by
    induction z with
    | tmul u v => simp
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, add_mul, hz, hw]
  have r (z : B) : firstLeg (z * ((1 : H) ⊗ₜ[k] (S) a)) φ = firstLeg z φ * (S) a := by
    induction z with
    | tmul u v => simp
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, add_mul, hz, hw]
  exact (l ((Δ) t)).trans (by rw [← right_integral_comul_slide ht, r]; rfl)

end CatLib.QuasitriangularStructure
