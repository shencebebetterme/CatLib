/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:14:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleLineUniqueness
public import CatLib.HopfAlgebra.Generation.LengthFiltration
public import CatLib.TensorCategory.CoendReconstruction.CoalgebraEquiv
public import CatLib.TensorCategory.CoendReconstruction.Invariance

/-! # Uniqueness of the pointed coalgebra in Takeuchi's theorem (EGNO 1.9.15)

An equivalence of the categories of finite comodules of two pointed
coalgebras respects the forgetful functors up to natural isomorphism.
Their coends therefore identify the two original coalgebras. This uses
neither finite-dimensionality of the coalgebras nor algebraic closure.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MatrixCoefficient
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

/-- Forgetting the coaction of a simple finite comodule over a pointed
coalgebra gives a one-dimensional vector space. -/
theorem IsPointedCoalgebra.finrank_forget_simple (h : IsPointedCoalgebra k A)
    (X : FiniteRightComodule k A) [Simple X] :
    Module.finrank k ((FiniteRightComodule.forget k A).obj X) = 1 := by
  have := finiteRational.isSimpleModule_of_simple (WithConv.linearEquiv k (A →ₗ[k] k)) X
  exact h.finrank_simple X

local notation "U" => FiniteRightComodule.forget k A
local notation "V" => FiniteRightComodule.forget k B

/-- EGNO 1.9.15, uniqueness. A linear equivalence of finite comodule
categories of pointed coalgebras determines a coalgebra isomorphism class. -/
theorem pointedCoalgebra_unique (ha : IsPointedCoalgebra k A) (hb : IsPointedCoalgebra k B)
    (E : FiniteRightComodule k A ≌ FiniteRightComodule k B) [E.functor.Linear k] :
    Nonempty (A ≃ₗc[k] B) := by
  have := E.functor.additive_of_preserves_binary_products
  have (X : FiniteRightComodule k A) : FiniteDimensional k ((E.functor ⋙ V).obj X) :=
    FiniteRightComodule.forget_obj_finite _
  obtain ⟨i⟩ := simpleLine_unique U (E.functor ⋙ V) (LocallyFinite.finite_length (k := k))
    ha.finrank_forget_simple (fun X _ => by
      have := simple_obj E.functor X
      exact hb.finrank_forget_simple _)
  let := hasCoend U
  let := hasCoend V
  exact ⟨(FiniteRightComodule.coendEquiv k A).symm.trans <|
    (pushEquiv U V E i).trans (FiniteRightComodule.coendEquiv k B)⟩

/-- Two pointed coalgebra presentations of the same linear abelian category
give isomorphic coalgebras. -/
theorem pointedCoalgebra_unique_of_presentations {C : Type*} [Category* C] [Abelian C]
    [Linear k C] (ha : IsPointedCoalgebra k A) (hb : IsPointedCoalgebra k B)
    (E : C ≌ FiniteRightComodule k A) (L : C ≌ FiniteRightComodule k B)
    [E.functor.Linear k] [L.functor.Linear k] : Nonempty (A ≃ₗc[k] B) := by
  have : (E.symm.trans L).functor.Linear k := inferInstanceAs ((E.inverse ⋙ L.functor).Linear k)
  exact pointedCoalgebra_unique ha hb (E.symm.trans L)

end CatLib
