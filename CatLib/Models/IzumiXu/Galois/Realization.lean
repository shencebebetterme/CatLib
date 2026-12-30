/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:55:49 +08:00
-/
module

public import CatLib.Models.IzumiXu.Catalog
public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.FusionCategory.FusionMultiplicity.VacuumTrace
public import CatLib.TensorCategory.Pivotal.SelfPairingTrace
public import CatLib.FusionCategory.FusionMultiplicity.VariableNumbering

/-! # Galois specializations of the Izumi–Xu recoupling matrices

Entrywise specialization preserves the two inverse, triangle and pentagon
identities. The nonzero vacuum channel provides the duals and computes
the self-pairing trace of the unique noninvertible line.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Galois
open CategoryTheory MonoidalCategory FusionMultiplicity FusionTable TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (s : Branch) (σ : ℂ ≃+* ℂ)

def coefficients : (rules s).Recoupling ℂ := (recoupling s).map σ.toRingHom

theorem vacuum_ne (a : Label) :
    (coefficients s σ).F a (dual a) a a (rules s).vacuum (rules s).vacuum ≠ 0 :=
  (map_ne_zero_iff σ σ.injective).mpr (IzumiXu.vacuum_ne s a)

theorem vacuum_eq (a : Label) : (coefficients s σ).G (dual a) a (dual a) (dual a)
    (rules s).vacuum (rules s).vacuum =
      (coefficients s σ).F a (dual a) a a (rules s).vacuum (rules s).vacuum :=
  congrArg σ (IzumiXu.vacuum_eq s a)

abbrev Space := (coefficients s σ).Space

instance : RigidCategory (Space s σ) :=
  (coefficients s σ).rigidOfDualLabels dual involutive fun a =>
    (coefficients s σ).exactPairingOfVacuum a (dual a) (vacuum_unique s a)
      (vacuum_ne s σ a) (vacuum_eq s σ a)

instance : FusionCategory ℂ (Space s σ) := FusionCategory.ofExisting ℂ (Space s σ)

abbrev line (a : Label) : Space s σ := GradedVec.line ℂ a

def labels := (coefficients s σ).numbering (Equiv.refl Label)

theorem table : categoryTable ℂ (labels s σ) = rule s :=
  (channels s).categoryTable_numbering (coefficients s σ) (Equiv.refl Label)

theorem catalog : categoryTable ℂ (ordering.trans (labels s σ)) = (row s).table := by
  rw [← IzumiXu.catalog s]
  funext a b c
  exact (congrFun (congrFun (congrFun (table s σ) (ordering a)) (ordering b)) (ordering c)).trans
    (IzumiXu.table s _ _ _).symm

def realization : Realization.{1,0} ℂ (row s).table_laws :=
  .ofTable ℂ _ (Space s σ) _ (catalog s σ)

@[instance_reducible] def pairing : ExactPairing (line s σ 3) (line s σ 3) :=
  (coefficients s σ).exactPairingOfVacuum 3 3 (vacuum_unique s 3)
    (vacuum_ne s σ 3) (vacuum_eq s σ 3)

theorem loop : pairingTrace ℂ (pairing s σ) (pairing s σ) = σ ((s.mult:ℂ) + t s) := by
  apply (pairingTrace_eq_iff _ _ _ _).mpr
  refine ((coefficients s σ).vacuum_loop 3 (vacuum_unique s 3)
    (vacuum_ne s σ 3) (vacuum_eq s σ 3)).trans ?_
  congr 1
  change (σ ((recoupling s).F 3 3 3 3 (rules s).vacuum (rules s).vacuum))⁻¹ = _
  rw [← map_inv₀]
  apply congrArg σ
  change ((recoupling s).F 3 (dual 3) 3 3 (rules s).vacuum (rules s).vacuum)⁻¹ = _
  simp only [IzumiXu.vacuum,ite_true]
  apply inv_eq_of_mul_eq_one_right
  have h : (t s:ℂ)^2 = 3 - (s.mult:ℂ) * t s := by exact_mod_cast t_square s
  linear_combination h / 3

end CatLib.IzumiXu.Galois
