/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:33:01 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FermionCharge
public import CatLib.Models.Ising.Fermion

/-! # Witt classes of the Ising categories of charges `ζ⁵` and `ζ⁷`

The cube of the latter phase is the former. The same relation holds in
the Witt group, by iterating condensation of the diagonal boson.
-/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory FusionCenter Witt
set_option backward.isDefEq.respectTransparency false

namespace SpinData
variable {X : Witt.Model ℂ} {a : ℂ} (w : SpinData X (dimension 2) a)

include w in
theorem fermionicFour (f : X.HasFermion) : FermionicFour X a := by
  let := SimpleClass.fintype ℂ X.C
  exact FermionicFour.of_ribbon f w.globalFPDim (w.positive rfl) w.multiplicative_charge

end SpinData

/-- Three copies of the Ising category of spin twist `ζ⁷` represent the
same Witt class as the Ising category of spin twist `ζ⁵`. -/
theorem model21_class (σ : ℂ ≃+* ℂ) (hσ : σ ζ = ζ ^ 3) :
    classOf (model21 σ) = 3 • classOf (model7 σ) := by
  have x := (model21Data σ hσ).fermionicFour (fermionModel21 σ)
  have y := (model7Data σ hσ).fermionicFour (fermionModel7 σ)
  obtain ⟨D,d,hd⟩ := y.add y
  obtain ⟨E,e,he⟩ := d.add y
  rw [← pow_add, ← pow_add, show (7 + 7 + 7 : ℕ) = 16 + 5 from rfl, pow_add,
    ζ_pow_sixteen, one_mul] at e
  rw [x.class_eq e, he, hd]
  abel

end CatLib.Ising
