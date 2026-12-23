/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:50:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.CycleCharacter

/-! # The character formula for arbitrary winding and a normalized integral -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.Cyclic
open CategoryTheory MonoidalCategory FiniteModuleRep HigherIndicator.Words
open FusionCenter FusionCenter.PivotalPair Module
open scoped TensorProduct Fin.NatCast
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u v
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
local notation "T" => tensorPowerObject
variable {ι : Type v}
local notation "L" => regular k H
open QuantumDouble

variable (V : PivotalPair (FiniteModuleRep k H)) (hv : bidualAutomorphism V.lift = 1)
local notation "W" => tensorPowerObject V.obj

omit [FiniteDimensional k H] in
theorem restrict_power (m j : ℕ) (x : ((W) (m+1)).invariants) :
    ((invariantRotation V m ^ j) x).val = (cyclicMap V m ^ j) x.val := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply]
    exact (invariantRotation_apply V m _).trans (congrArg (cyclicMap V m) ih)

include hv in
omit [FiniteDimensional k H] in
theorem period_power (m : ℕ) : invariantRotation V m ^ (m+1) = 1 := by
  have e : cyclicMap V m ^ (m+1) = 1 := by
    let b := Module.finBasis k V.obj.V
    apply (basis V.obj b (m+1)).ext
    intro w
    rw [cyclic_power V hv]
    have eq : w ∘ shift (m+1) ((m+1 : ℕ) : ℤ) = w := by
      funext j
      rw [Function.comp_apply,shift_nat]
      simp
    rw [eq]
    rfl
  ext x
  exact (restrict_power V m _ x).trans (DFunLike.congr_fun e _)

theorem zpow_reduce {G : Type*} [Group G] (g : G) (n : ℕ) [NeZero n] (h : g ^ n = 1)
    (r : ℤ) : g ^ r = g ^ (r : ZMod n).val := by
  have e : (n : ℤ) ∣ r - (r : ZMod n).val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp)
  obtain ⟨z,hz⟩ := e
  rw [← zpow_natCast,← div_eq_one,div_eq_mul_inv,← zpow_sub,hz,zpow_mul,zpow_natCast,h,one_zpow]

open HopfAlgebra
variable {t : H} (ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
  (norm : Bialgebra.counitAlgHom k H t = 1)

include ht norm in
omit [FiniteDimensional k H] in
theorem average_trace (m j : ℕ) :
    LinearMap.trace k _ (invariantRotation V m ^ j).toLinearMap =
      LinearMap.trace k _ (((W) (m+1)).ρ t ∘ₗ (cyclicMap V m ^ j)) := by
  let X := (W) (m+1)
  let f := X.ρ t ∘ₗ (cyclicMap V m ^ j)
  have mem (x : X.V) : f x ∈ X.invariants := by
    intro a
    change X.ρ a (X.ρ t _) = _
    rw [← Module.End.mul_apply,← map_mul,ht,map_smul]
    rfl
  let g := f.codRestrict _ mem
  have e : (invariantRotation V m ^ j).toLinearMap = g ∘ₗ X.invariants.subtype := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    let y := (invariantRotation V m ^ j) x
    change y.val = X.ρ t ((cyclicMap V m ^ j) x.val)
    rw [← restrict_power]
    exact ((y.property t).trans (by
      change Bialgebra.counitAlgHom k H t • y.val = _
      rw [norm,one_smul])).symm
  rw [e,LinearMap.trace_comp_comm']
  rfl

include hv ht norm in
/-- Shimizu (7.3). A normalized left integral and the identity bidual
automorphism suffice. No restriction on the field or the winding. -/
theorem formula [Fintype ι] (b : Basis ι k V.obj.V) (m : ℕ) (r : ℤ) :
    positive k V m r = cycles V.obj b (m+1) r (delta k (m+1) t) := by
  classical
  have he : shift (m+1) r = shift (m+1) ((r : ZMod (m+1)).val : ℤ) := by
    funext j
    apply (ZMod.finEquiv _).injective
    simp [shift_apply]
  rw [trace_invariantRotation,zpow_reduce _ _ (period_power V hv m),
    average_trace V ht norm,cycles_delta,LinearMap.trace_eq_matrix_trace k (basis V.obj b (m+1))]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,LinearMap.comp_apply,cyclic_power V hv,he]

end CatLib.HopfIndicator.Cyclic
