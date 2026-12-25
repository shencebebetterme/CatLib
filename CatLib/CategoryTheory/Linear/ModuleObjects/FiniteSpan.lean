/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:28:21 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.ScalarEvaluation
public import Mathlib.RingTheory.Finiteness.Basic

/-! # A necessary finiteness condition in Proposition 3
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

namespace Families
open MonoidalCategory
open scoped ModuleCat TensorProduct
variable (k : Type u) [CommRing k] (I : Type u)

variable (K : Type u) [CommRing K] [Algebra k K]

variable {k I K}

/-- A finite tensor sum can involve only a finitely generated module of coefficients. -/
theorem finite_span (x : Subalgebra.center k K ⊗[k] End (𝟭 (Objects k I))) :
    ∃ P : Submodule k K, P.FG ∧ ∀ i, value (baseChange k K (𝟭 (Objects k I)) x) i ∈ P := by
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    refine ⟨Submodule.span k {a.val}, Submodule.fg_span_singleton _, fun i => ?_⟩
    rw [tmul_value]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a.val))
  | add x y hx hy =>
    obtain ⟨P,hP,p⟩ := hx
    obtain ⟨Q,hQ,q⟩ := hy
    refine ⟨P ⊔ Q, hP.sup hQ, fun i => ?_⟩
    rw [map_add, value_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (p i)) (Submodule.mem_sup_right (q i))

theorem diagonal_finite (a : I → K)
    (h : diagonal (k := k) a ∈ Set.range (baseChange k K (𝟭 (Objects k I)))) :
    ∃ P : Submodule k K, P.FG ∧ ∀ i, a i ∈ P := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨P,hP,p⟩ := finite_span x
  exact ⟨P,hP,fun i => by simpa only [hx, diagonal_value] using p i⟩

/-- A single index set suffices to force finite generation. -/
theorem finite_of_surjective
    (h : Function.Surjective (baseChange k K (𝟭 (Objects k K)))) : Module.Finite k K := by
  obtain ⟨P,hP,p⟩ := diagonal_finite (id : K → K) (k := k) (h _)
  have e : P = ⊤ := Submodule.eq_top_iff'.mpr p
  exact Module.Finite.of_fg_top (e ▸ hP)

theorem nonfinite (h : ¬Module.Finite k K) :
    ¬Function.Surjective (baseChange k K (𝟭 (Objects k K))) := fun s => h (finite_of_surjective s)

end Families

end CatLib.ModuleObjects
