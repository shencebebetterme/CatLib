/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:06:11 +08:00
-/
module

public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible

/-! # Logarithmic coordinates on tangent decorations

For a sphere with three ordered points fixed at 0, 1 and ∞ there are
three freely chosen nonzero tangent coordinates. We work in such a
trivialization, allowing any finite set of decorations.
-/

@[expose] public section
noncomputable section
namespace CatLib.ConformalBlocks
open Complex Topology
variable {ι : Type*}

def tangentCoordinates (z : ι → ℂ) : ι → {w : ℂ // w ≠ 0} :=
  fun i => ⟨exp (z i), exp_ne_zero _⟩

def tangentShift (n : ι → ℤ) (z : ι → ℂ) : ι → ℂ :=
  fun i => z i + n i * (2 * Real.pi * I)

theorem tangentShift_add (m n : ι → ℤ) (z : ι → ℂ) :
    tangentShift (m + n) z = tangentShift m (tangentShift n z) := by
  ext i : 1
  simp only [tangentShift, Pi.add_apply, Int.cast_add]
  ring

theorem tangentShift_free (n : ι → ℤ) (z : ι → ℂ) (h : tangentShift n z = z) :
    n = 0 := by
  funext i
  have e : (n i : ℂ) * (2 * Real.pi * I) = 0 :=
    add_left_cancel ((congrFun h i).trans (add_zero (z i)).symm)
  have h0 := (mul_eq_zero.mp e).resolve_right (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  exact_mod_cast h0

theorem tangentCoordinates_fiber (x y : ι → ℂ) :
    tangentCoordinates x = tangentCoordinates y ↔ ∃ n, x = tangentShift n y := by
  simp only [funext_iff, tangentCoordinates, Subtype.ext_iff, exp_eq_exp_iff_exists_int,
    tangentShift]
  exact Classical.skolem

/-- The space of nonzero decorations carries the orbit quotient topology. -/
theorem tangentCoordinates_quotient (ι : Type*) :
    IsQuotientMap (tangentCoordinates (ι:=ι)) := by
  have ho : IsOpenMap (tangentCoordinates (ι:=ι)) :=
    IsOpenMap.piMap (fun _ => Complex.isCoveringMap_exp.isOpenMap)
      (Filter.Eventually.of_forall fun _ y => ⟨log y.val, Subtype.ext (exp_log y.property)⟩)
  refine ho.isQuotientMap (by unfold tangentCoordinates; fun_prop) ?_
  exact fun y => ⟨fun i => log (y i).val, funext fun i => Subtype.ext (exp_log (y i).property)⟩

theorem tangentShift_holomorphic [Fintype ι] (n : ι → ℤ) :
    Differentiable ℂ (tangentShift n) := by
  change Differentiable ℂ (fun z : ι → ℂ => z + (fun i => n i * (2 * Real.pi * I)))
  fun_prop

theorem decoratedTriple :
    ContractibleSpace (Fin 3 → ℂ) ∧ ConnectedSpace (Fin 3 → {w : ℂ // w ≠ 0}) := by
  have h := tangentCoordinates_quotient (Fin 3)
  exact ⟨inferInstance, h.surjective.connectedSpace h.continuous⟩

end CatLib.ConformalBlocks
