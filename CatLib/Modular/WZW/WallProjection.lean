/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:50:39 +08:00
-/
module

public import CatLib.Modular.WZW.WallCharacter
public import CatLib.Modular.WZW.LongestProjection

/-! # First-wall simples in the trace quotient

A simple object of the ribbon category with the cleared character
of a wall weight has identically zero trace. It therefore disappears
under the same projection that preserves the interior lines.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
    (X : h.RibbonAmbient) [Fintype X.obj.obj.obj.Index]
    (a : Fin t.rank → ℕ) (ha : t.level a = k+1) (hw : t.HasFormalCharacter k X.obj.obj.obj.p a)
include ha hw

theorem trace_id_first_wall : h.ambientCyclicTrace.tr X (𝟙 X) = 0 := by
  change (h.ambientRibbon.trace (𝟙 X)).asHom = 0
  have e := (h.ambientTrace_eq_smul_iff (𝟙 X) 0).mpr (by
    rw [h.trace]
    exact t.pivotalDim_first_wall k X.obj.obj.obj.p a ha hw)
  rwa [zero_smul] at e

variable [Simple X]

theorem trace_first_wall (f : X ⟶ X) : h.ambientCyclicTrace.tr X f = 0 := by
  obtain ⟨z,rfl⟩ := endomorphism_simple_eq_smul_id ℂ f
  rw [map_smul, h.trace_id_first_wall X a ha hw, smul_zero]

theorem projected_first_wall : IsZero (h.ambientProjection.obj X) :=
  (h.ambientCyclicTrace.isZero_project_iff (indecomposable_of_simple X)).mpr
    (h.trace_id_first_wall X a ha hw)

end CatLib.WZW.DynkinType.LongestAction
