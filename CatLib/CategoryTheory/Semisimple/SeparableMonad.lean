/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.FiniteMonadAlgebras
public import CatLib.CategoryTheory.MonadSections
public import CatLib.CategoryTheory.Semisimple.NaturalRetract
public import CatLib.CategoryTheory.SplitMonadAlgebra

/-! # Algebras of separable linear monads

The free–forgetful adjunction exhibits the identity on algebras as a
natural retract through the base. No splitting field is needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits

variable {C : Type*} [Category* C] {T : Monad C}

/-- The splitting of an idempotent on a carrier lifts to its algebra. -/
theorem MonadAlgebras.isIdempotentComplete [IsIdempotentComplete C] (T : Monad C) :
    IsIdempotentComplete T.Algebra := ⟨fun A e he => by
  obtain ⟨Z, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split A.A e.f
    (congrArg Monad.Algebra.Hom.f he)
  let d := splitRetract e i q hiq hqi
  exact ⟨_, d.i, d.r, d.retract, Monad.Algebra.Hom.ext hqi⟩⟩

variable [Preadditive C] [(T : C ⥤ C).Additive]

/-- Finite products are created by the forgetful functor. -/
theorem MonadAlgebras.hasFiniteBiproducts [HasFiniteBiproducts C]
    (T : Monad C) [(T : C ⥤ C).Additive] : HasFiniteBiproducts T.Algebra := by
  have : HasFiniteProducts T.Algebra :=
    ⟨fun _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape T.forget⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- A separable linear monad on a finite semisimple category has a finite
semisimple category of algebras. -/
theorem MonadSeparation.isFiniteSemisimple {k : Type*} [Field k] [Linear k C]
    [(T : C ⥤ C).Linear k] (s : MonadSeparation T) (h : Linear.IsFiniteSemisimple k C) :
    Linear.IsFiniteSemisimple k T.Algebra := by
  have := h.toIsSemisimpleCategory
  have := MonadAlgebras.isIdempotentComplete T
  have := MonadAlgebras.hasFiniteBiproducts T
  exact h.of_naturalRetract T.forget T.free s.counitSection T.adj.counit s.counitSection_counit

end CatLib
