/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:51:30 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Indicators.WindingFormula
public import CatLib.HopfAlgebra.Indicators.AdjointRotation
public import CatLib.HopfAlgebra.Indicators.PivotRecognition
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.TraceRetraction
public import CatLib.HopfAlgebra.IntegralPairingRight

/-! # Winding indicators of the adjoint object of a semisimple Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.Adjoint
open WithConv IntegralPairing
open scoped RingTheory.LinearMap
open CategoryTheory MonoidalCategory HopfAlgebra Coalgebra FiniteModuleRep QuantumDouble
open FusionCenter FusionCenter.PivotalPair LeftCoideal HigherIndicator
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "S" => antipode k (A := H)
local notation "Δ" => comul (R := k) (A := H)
variable [FiniteDimensional k H] [CharZero k] [IsSemisimpleRing H]
local notation "Λ" => HigherIndicator.integral k H
local notation "s" => LinearEquiv.ofBijective (antipode k (A := H)) (finite_antipode_bijective k H)
variable {l : WithConv (Module.Dual k H)}
  (hl : l ∈ leftIntegrals (dualCounit k H)) (norm : l.ofConv (HigherIndicator.integral k H) = 1)

attribute [local instance] dualHopfAlgebra

variable (k H) in
theorem flipped {ι : Type*} (r : Coalgebra.Repr k (Λ) ι) :
    ∑ i ∈ r.index, r.right i ⊗ₜ[k] r.left i = Δ (Λ) := by
  have e : Δ (Λ) = integralRotation k H (Δ (Λ)) := by
    apply rotation_of_nakayama
    intro f g
    have h : antipode k (antipode k f) = f := by
      apply WithConv.ext
      exact LinearMap.ext fun x => congrArg f.ofConv (Regular.square x)
    rw [h,bidual_apply,bidual_apply,cyclic]
  refine Eq.trans ?_ e.symm
  rw [← r.eq,map_sum]
  simp only [integralRotation_tmul,Regular.square]

include hl norm in
theorem trace_formula {ι : Type*} (r : Coalgebra.Repr k (Λ) ι) (f : Module.End k H) :
    LinearMap.trace k H f =
      ∑ i ∈ r.index, l.ofConv (f (r.left i) * S (r.right i)) := by
  let b : Coalgebra.Repr k (Λ) ι := ⟨r.index,r.right,r.left,flipped k H r⟩
  have inv (x : H) : (s).symm x = S x := by
    apply (s).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (Regular.square x).symm
  have e : f = ∑ i ∈ r.index, (l.ofConv ∘ₗ LinearMap.mulLeft k (S (r.right i))).smulRight
        (f (r.left i)) := by
    refine LinearMap.ext fun x => ?_
    have h := congrArg f (expand_right k H (integral_mem k H) hl b x)
    simp only [b,inv,norm,one_smul,map_sum,map_smul] at h
    rw [LinearMap.sum_apply]
    exact h.symm
  conv_lhs => rw [e,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_smulRight]
  have h := nakayama_of_coincident k H
    (hasCoincidentIntegrals_of_isSemisimpleRing _) hl (S (r.right i)) (f (r.left i))
  rw [Regular.square] at h
  exact h.symm

local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

variable {I : FiniteModuleRep k H ⥤ Center (FiniteModuleRep k H)} (a : Center.forget _ ⊣ I)
local notation "Z" => I.obj (𝟙_ (C))
local notation "p" => a.counit.app (𝟙_ (C))
local notation "A" => adjoint a

theorem canonical : bidualAutomorphism (A).lift = 1 := by
  apply LinearEquiv.ext
  intro x
  apply (coordinates a).injective
  exact (pivotal_value a x).trans (Regular.square _)

include hl norm in
/-- Equation (7.4), with an arbitrary presentation of the coproduct of the integral. -/
theorem character {ι : Type*} (r : Coalgebra.Repr k (Λ) ι) (h : H) :
    Cyclic.chi (A).obj h =
      ∑ i ∈ r.index, l.ofConv (adjointAverage (ℛ k h) (r.left i) * S (r.right i)) := by
  erw [Cyclic.chi,← LinearMap.trace_conj' _ (coordinates a),trace_formula hl norm r]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (coordinates a).conj ((A).obj.ρ h) (r.left i) = adjointAverage (ℛ k h) (r.left i) :=
    (action a ((coordinates a).symm (r.left i)) h).trans
      (congrArg (adjointAverage (ℛ k h)) ((coordinates a).apply_symm_apply _))
  rw [e]

/-- Shimizu's adjoint character with the paper's normalized dual integral. -/
def chiAd (l : WithConv (Module.Dual k H)) (h : H) : k :=
  let r := ℛ k (Λ)
  ∑ i ∈ r.index, l.ofConv (adjointAverage (ℛ k h) (r.left i) * S (r.right i))

/-- The character product functional of Theorem 7.4. -/
def evaluation (m : ℕ) (r : ℤ) :
    Module.Dual k (tensorPowerObject (regular k H) (m+1)).V :=
  Cyclic.cycles (A).obj (Module.finBasis k (A).obj.V) (m+1) r

include hl norm in
theorem evaluation_pure (m : ℕ) (r : ℤ) (x : Fin (m+1) → H) :
    evaluation a m r (Cyclic.pure (regular k H) (m+1) x) =
      Cyclic.products r (chiAd l) x := by
  rw [evaluation,Cyclic.cycles_pure]
  have e : Cyclic.chi (A).obj = chiAd l := funext (character hl norm a (ℛ k (Λ)))
  rw [e]

/-- Theorem 7.4. Evaluate on the iterated coproduct of the normalized
integral. The value on pure tensors is given by `evaluation_pure`. -/
theorem formula (m : ℕ) (r : ℤ) :
    positive k (A) m r = evaluation a m r (Cyclic.delta k (m+1) (Λ)) :=
  Cyclic.formula _ (canonical a) (integral_mem k H) (integral_norm k H) _ m r

theorem evaluation_regular (m : ℕ) (r : ℤ) (x : Fin (m+1) → H) :
    evaluation a m r (Cyclic.pure (regular k H) (m+1) x) =
      Cyclic.products r (chiAd (regularCharacter k H)) x :=
  evaluation_pure trace_integral (regular_integral k H) a m r x

end CatLib.HopfIndicator.Adjoint
