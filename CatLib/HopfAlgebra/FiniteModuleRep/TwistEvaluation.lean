/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:55:16 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery

/-! # Detecting tensors by finite-dimensional representations

A single representation with a vector giving a bijective evaluation map
suffices. This is the regular representation up to a change of coordinates.
The argument works even if the algebra lives in a larger universe than its
finite-dimensional representations.
-/

@[expose] public section
namespace CatLib.FiniteModuleRep
open CategoryTheory QuasiBialgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]

/-- The evaluation of the algebra on a suitable representation is a linear bijection. -/
theorem exists_bijective_eval :
    ∃ X : FiniteModuleRep k H, ∃ x : X.V, Function.Bijective (X.eval x) := by
  let := finiteAbelianOfLarge k H
  obtain ⟨X, x, hx⟩ := FiberEnd.exists_bijective_evaluation k (forget k H)
  refine ⟨X, x, ?_⟩
  rw [← endEvaluation_comp_endAlgEquivOfLarge]
  exact hx.comp (endAlgEquivOfLarge k H).bijective

/-- Finite-dimensional representations separate algebra elements. -/
theorem action_ext {a b : H} (h : ∀ X : FiniteModuleRep k H, X.ρ a = X.ρ b) : a = b := by
  obtain ⟨X, x, hx⟩ := exists_bijective_eval k H
  exact hx.injective (LinearMap.congr_fun (h X) x)

/-- Tensor product actions separate elements of the tensor square. -/
theorem tensorAction_ext {a b : H ⊗[k] H}
    (h : ∀ X Y : FiniteModuleRep k H, X.tensorAction Y a = X.tensorAction Y b) : a = b := by
  obtain ⟨X, x, hx⟩ := exists_bijective_eval k H
  apply (TensorProduct.map_bijective hx hx).injective
  rw [← tensorAction_apply_tmul, ← tensorAction_apply_tmul, h]

/-- Triple tensor actions separate elements of the right-associated tensor cube. -/
theorem tripleAction_ext {a b : H ⊗[k] (H ⊗[k] H)}
    (h : ∀ X Y Z : FiniteModuleRep k H, tripleAction X Y Z a = tripleAction X Y Z b) : a = b := by
  obtain ⟨X, x, hx⟩ := exists_bijective_eval k H
  apply (TensorProduct.map_bijective hx (TensorProduct.map_bijective hx hx)).injective
  rw [← tripleAction_apply, ← tripleAction_apply, h]

end CatLib.FiniteModuleRep
