/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:44:37 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Action
public import CatLib.TensorCategory.Resize
public import CatLib.HopfAlgebra.FiniteTakeuchi
public import CatLib.CategoryTheory.Abelian.FiniteWattsMonoidal
public import CatLib.CategoryTheory.Abelian.FiniteBimoduleLinear

/-! # Realization over the finite bimodules of a finite-dimensional algebra -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
variable (k : Type u) [Field k] (C : Type v) [Category.{u} C] [FiniteTensorCategory k C]
    (R : Type u) [Ring R] [Algebra k R] [FiniteDimensional k R] [IsNoetherianRing R]

open FiniteEilenbergWatts FiniteAbelianCategory

theorem over_presentation (e : C ≌ FGModuleCat.{u} R) [e.functor.Linear k] :
    Realization k C (FiniteBimodule k R) := by
  let := Monoidal.transport e
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.functor.Monoidal := (inferInstance : (Monoidal.equivalenceTransported e).functor.Monoidal)
  let : e.symm.functor.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported e).symm.functor.Monoidal)
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  let : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  let := FiniteTensorCategory.ofMonoidalEquivalence k e.symm
  let E := evaluationEquivalence k R
  let : E.functor.Additive := evaluation_additive k R
  let : E.functor.Linear k := evaluation_linear k R
  let : E.functor.Monoidal := evaluation_monoidal k R
  exact Realization.pull k e (regular_action k (FGModuleCat.{u} R) E)

/-- Theorem 7.6 in the bimonad presentation of Theorem 7.1, over an arbitrary field. -/
theorem finite :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
      (_ : IsNoetherianRing A), Realization k C (FiniteBimodule k A) := by
  let A := basicAlgebra k C
  let := IsNoetherianRing.of_finite k A
  exact ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,
    over_presentation k C A (basicEquivalence k C)⟩

end CatLib.HopfAlgebroid
