/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:41:46 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FermionCharge
public import CatLib.FusionCategory.Witt.ChargeRank

/-! # Anisotropy at dimension four and nontrivial charge -/

@[expose] public section
noncomputable section
namespace CatLib.Witt.FermionicFour
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {X Y : Model ℂ} {z : ℂ} (x : FermionicFour X z) (nz : z ≠ 1)
include x nz

/-- A proper condensation would have dimension at most one, which
contradicts preservation of a nontrivial positive central charge. -/
theorem anisotropic : IsCompletelyAnisotropic ℂ X.C := by
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,hr,e⟩ := x.ribbon
  intro A a ha
  by_contra proper
  have lo := two_le_fusionFPDim_of_nontrivial_algebra ℂ A ha.not_isZero proper
  have hi := two_le_local_globalFPDim_of_charge_ne_one (X := X) hr (e.trans_ne nz) A ha
  rw [x.dim] at hi
  nlinarith

/-- In the same Witt class, any representative with trivial group of
invertibles must admit a proper condensation. Otherwise uniqueness of
the anisotropic representative would transport a fermion to it. -/
theorem not_anisotropic_of_class_eq (eq : classOf Y = classOf X)
    (inv : ∀ V : Y.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ Y.C)) :
    ¬ IsCompletelyAnisotropic ℂ Y.C := by
  intro h
  obtain ⟨F⟩ := anisotropic_unique eq.symm (x.anisotropic nz) h
  obtain ⟨f,hf⟩ := x.fermion
  have t := hf.map F.equiv.functor
  exact t.ne_unit (inv _ t.invertible)

end CatLib.Witt.FermionicFour
