/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:02:07 +08:00
-/
module

public import CatLib.Models.FiniteVectorSpaces
public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import CatLib.TensorCategory.Classification
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Composition length of tensor powers in Vec (EGNO 9.11.2) -/

@[expose] public section
namespace CatLib.FiniteVectorSpaces
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k]

/-- Each simple quotient is a line, over any field. -/
theorem length_eq_finrank {V : FGModuleCat.{u} k} (s : ObjectCompositionSeries V) :
    s.length = Module.finrank k V := by
  let P := FGModuleCat.of k k
  let := projective k P
  have rank (W : FGModuleCat.{u} k) : Module.finrank k (P ⟶ W) = Module.finrank k W := by
    let e : (P ⟶ W) ≃ₗ[k] W :=
      InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
        LinearMap.ringLmapEquivSelf k k W
    exact e.finrank_eq
  induction s with
  | @zero V h =>
    let : Subsingleton (P ⟶ V) := ⟨h.eq_of_tgt⟩
    rw [← rank, Module.finrank_zero_of_subsingleton]
    rfl
  | snoc S ex simple prev ih =>
    obtain ⟨e⟩ := line_iso_simple k S.X₃
    have add := finrank_projectiveHom_shortExact k P S ex
    rw [rank, rank, rank, ← (FGModuleCat.isoToLinearEquiv e).finrank_eq, Module.finrank_self] at add
    rw [add, ← ih]
    simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]

/-- The zeroth power has length one, including for the zero vector space. -/
theorem length_tensorPower (V : FGModuleCat.{u} k) (n : ℕ)
    (s : ObjectCompositionSeries (tensorPowerObject V n)) :
    s.length = Module.finrank k V ^ n := by
  rw [length_eq_finrank]
  clear s
  induction n with
  | zero => rw [pow_zero]; exact Module.finrank_self k
  | succ n ih =>
    rw [tensorPowerObject, pow_succ', ← ih]
    exact Module.finrank_tensorProduct

theorem subexponentialGrowth : HasSubexponentialGrowth (FGModuleCat.{u} k) := by
  intro V
  refine ⟨max 1 (Module.finrank k V : ℝ), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro n s
  rw [length_tensorPower, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right ..) n

end CatLib.FiniteVectorSpaces
