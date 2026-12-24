/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:13:00 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Ribbon
public import CatLib.HopfAlgebra.Quantum.Factorizability
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction
public import CatLib.HopfAlgebra.QuantumDouble.Coefficients
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic

/-! # Testing transparency on the regular representation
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
open Coalgebra WithConv HopfAlgebra QuasitriangularStructure
open scoped RingTheory.LinearMap ModuleCat
local notation "C" => FiniteModuleRep k H
local notation "L" => regular k H
local notation "𝜀" => counit (R := k) (A := H)
variable (q : QuasitriangularStructure k H) (X : FiniteModuleRep k H)

theorem contract_regular (t : H ⊗[k] H) (φ : Module.Dual k H) (x : X.V) :
    QuantumDouble.contract k H X.V φ (((L).tensorAction X t) ((1 : H) ⊗ₜ[k] x)) =
      X.ρ (firstLeg t φ) x := by
  induction t with
  | tmul a b =>
    rw [tensorAction_tmul, TensorProduct.map_tmul, regular_ρ_apply, mul_one,
      QuantumDouble.contract_tmul, firstLeg_tmul, map_smul, LinearMap.smul_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- Without any rank condition on the monodromy, transparency forces the
image of every Drinfeld coefficient to act by its counit. -/
theorem drinfeld_action_of_centralizes :
    letI := braidedCategory q
    Centralizes (L) X → ∀ (φ : Module.Dual k H) (x : X.V),
      X.ρ (q.drinfeldMap φ) x = φ 1 • x := by
  let := braidedCategory q
  intro e φ x
  have eq := doubleBraiding_hom q (L) X
  rw [show (doubleBraiding (L) X).hom = 𝟙 _ from e] at eq
  rw [drinfeldMap, ← contract_regular]
  exact (congrArg (QuantumDouble.contract k H X.V φ)
    (LinearMap.congr_fun eq.symm ((1 : H) ⊗ₜ[k] x))).trans (QuantumDouble.contract_tmul _ _ _ _ _ _)

omit [FiniteDimensional k H] in
theorem centralizes_of_counit (h : ∀ (a : H) (x : X.V), X.ρ a x = (𝜀) a • x)
    (Y : C) : letI := braidedCategory q; Centralizes Y X := by
  let := braidedCategory q
  have triv (t : H ⊗[k] H) (y : Y.V) (x : X.V) :
      Y.tensorAction X t (y ⊗ₜ[k] x) = (Y.ρ (counitLast t) y) ⊗ₜ[k] x := by
    induction t with
    | tmul a b =>
      rw [tensorAction_tmul, TensorProduct.map_tmul, h]
      change Y.ρ a y ⊗ₜ[k] ((𝜀) b • x) = (Y.ρ ((𝜀) b • a) y) ⊗ₜ[k] x
      rw [map_smul, LinearMap.smul_apply, TensorProduct.smul_tmul]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, TensorProduct.add_tmul]
  apply hom_ext
  apply ModuleCat.hom_ext
  rw [doubleBraiding_hom q]
  apply TensorProduct.ext'
  intro y x
  change Y.tensorAction X (q.flipped.val * q.R.val) (y ⊗ₜ[k] x) = y ⊗ₜ[k] x
  rw [triv, q.counitLast_monodromy, map_one]
  rfl

theorem centralizes_regular_iff (hq : q.IsFactorizable) :
    letI := braidedCategory q
    Centralizes (L) X ↔ ∀ (a : H) (x : X.V), X.ρ a x = (𝜀) a • x := by
  let := braidedCategory q
  refine ⟨fun h a x => ?_, fun h => centralizes_of_counit k H q X h _⟩
  obtain ⟨φ, rfl⟩ := hq.2 a
  rw [drinfeld_action_of_centralizes k H q X h, q.counit_drinfeldMap]

end CatLib.FiniteModuleRep
