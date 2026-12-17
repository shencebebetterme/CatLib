/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:03:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Ribbon.SMatrix
public import CatLib.FusionCategory.Grothendieck.FusionRing
public import CatLib.LinearAlgebra.ProportionalRows

/-! # Centralization and the categorical S-matrix

For a centralizing pair the unnormalized S-entry factors into pivotal dimensions.
Consequently the tensor unit is the only simple class centralizing every simple
in a modular fusion category. The pivot in the formula is induced by the chosen ribbon.
-/

@[expose] public section
open CategoryTheory MonoidalCategory
open CatLib.FusionCenter

namespace CatLib

variable {C : Type*} [Category* C]

/-- It suffices to test transparency against the chosen simple representatives. -/
theorem ModularFusionCategory.centralizes_simples_iff (k : Type*) [Field k]
    [M : ModularFusionCategory k C] (i : SimpleClass C) :
    (∀ j : SimpleClass C, Centralizes i.rep j.rep) ↔ i = fusionUnitClass k := by
  classical
  have hu (j : SimpleClass C) : Centralizes (fusionUnitClass (C := C) k).rep j.rep := by
    have h : Centralizes j.rep (𝟙_ C) := by
      change (β_ _ _).hom ≫ (β_ _ _).hom = _
      simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
    exact (h.of_mono_right (fusionUnitClassRepIso (C := C) k).hom).symm
  constructor
  · intro hi
    let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
    let := Fintype.ofFinite (SimpleClass C)
    exact eq_of_rows_on_line (ModularFusionCategory.isUnit_sMatrix k)
      (fun j => M.ribbon.sMatrix_of_centralizes k i j (hi j))
      (fun j => M.ribbon.sMatrix_of_centralizes k _ j (hu j))
  · rintro rfl
    exact hu

end CatLib
