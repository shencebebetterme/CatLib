/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:51:21 +08:00
-/
module

public import CatLib.Modular.WZW.TypeOne
public import CatLib.Modular.WZW.ActualCharacter

/-! # Evaluation of a type-one character at any shifted weight -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank

/-- An integral monomial evaluated at a shifted dominant label of arbitrary level. -/
def probePhase (a : I → ℕ) (x : t.levelForm.lattice) : ℂ :=
  weightExponential t.levelForm.form (t.shiftedLevel k) (t.shiftWeight a) (Multiplicative.ofAdd x)

/-- Character of a finite-dimensional type-one module on the level torus. -/
def probeValue (Y : t.TypeOneModules k) (a : I → ℕ) : ℂ :=
  letI := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
  ∑ i, t.probePhase k a (t.dynkinCoordinates.symm (Y.obj.p.degree i))

theorem probeValue_eq (Y : t.TypeOneModules k) (a : I → ℕ) [Fintype Y.obj.Index] :
    t.probeValue k Y a = ∑ i, t.probePhase k a (t.dynkinCoordinates.symm (Y.obj.p.degree i)) := by
  unfold probeValue
  congr
  exact Subsingleton.elim _ _

theorem probeValue_integrable (a b : Weight t k) :
    t.probeValue k a.integrableModule b.val = a.actualCharacter b := by
  let : Fintype a.integrableModule.obj.Index := a.alcoveFintype
  rw [t.probeValue_eq]
  rfl

end CatLib.WZW.DynkinType
