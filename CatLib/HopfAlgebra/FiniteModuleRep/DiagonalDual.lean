/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:17:21 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.BlockMultiplicity
public import CatLib.HopfAlgebra.FiniteModuleRep.Factorizable
public import CatLib.HopfAlgebra.FiniteModuleRep.DualEvaluation
public import CatLib.HopfAlgebra.Quantum.IntegralEquiv
public import CatLib.TensorCategory.Distinguished.Duality
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-! # Duality of the regular bimodule of a unimodular quasitriangular Hopf algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra
open scoped RingTheory.LinearMap ModuleCat
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "S" => antipode k (A := H)
local notation "I" => FiniteModuleRep.unit k (B)
local notation "A" => regularBimodule k H
local notation "E" => augmentation k H
local notation "𝜀" => counit (R := k)
open Module

variable (q : QuasitriangularStructure k H)
local notation "ε₀" => Bialgebra.counitAlgHom k H
variable {t : H} (hl : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H))
  (nz : t ≠ 0) (hr : t ∈ rightIntegrals (Bialgebra.counitAlgHom k H))
local notation "Φ" => QuasitriangularStructure.integralEquiv q hl nz

include hr in
theorem integralEquiv_comm (a : B) (φ : Dual k H) :
    (Φ) ((FiniteModuleRep.dual (A)).ρ a φ) = (A).ρ a ((Φ) φ) := by
  induction a with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    have e : (FiniteModuleRep.dual (A)).ρ (a ⊗ₜ[k] b) φ =
        ((φ.comp (LinearMap.mulRight k ((S) ((S) b)))).comp (LinearMap.mulLeft k ((S) a))) := by
      apply LinearMap.ext
      intro x
      change H at x
      change φ ((A).ρ ((S) a ⊗ₜ[k] (S) b) x) = φ (((S) a * x) * (S) ((S) b))
      rw [regularBimodule_tmul]
    rw [e, regularBimodule_tmul, QuasitriangularStructure.integralEquiv_action q hl nz hr]

/-- Radford's map corrected by the Drinfeld element as an isomorphism
of modules over the tensor square, as in FGS Proposition 5.7. -/
def regularDualIso : (FiniteModuleRep.dual (A)) ≅ A :=
  isoMk (X := (FiniteModuleRep.dual (A))) (Y := A) (Φ).toModuleIso (integralEquiv_comm k H q hl nz hr)

theorem regularDualIso_apply (φ : Dual k H) :
    (regularDualIso k H q hl nz hr).hom.hom.hom φ = (Φ) φ := rfl

theorem regularDualIso_counit :
    (regularDualIso k H q hl nz hr).hom.hom.hom (counit (R := k) («A» := H)) = t :=
  QuasitriangularStructure.integralEquiv_counit q hl nz hr

end Diagonal

end CatLib.FiniteModuleRep
