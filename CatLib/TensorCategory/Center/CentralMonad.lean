/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:22:50 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteCentralizer
public import CatLib.TensorCategory.Center.Monad.IdentityCentralizer
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict

/-! # Central Hopf monads of finite multitensor categories

Neither theorem needs coends as input. For the category itself the
centralizer is taken at the identity. For algebras of a right exact
Hopf monad the same representability theorem constructs its double.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory Limits MonoidalCategory Bimonad
open scoped Centralizer Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FiniteMultitensorCategory k C]

/-- The finite category's centre is a category of modules, over C. -/
theorem finiteCenter :
    ∃ (T : Monad C) (_ : IsBimonad T), Hopf T ∧
      ∃ (r : RMatrix T) (e : IsoCat (Center C) T.Algebra),
        e.functor ⋙ T.forget = Center.forget C ∧
        letI := r.braiding
        ∃ _ : e.functor.Braided, StrictMonoidal e.functor := by
  let P := identityCentralizer k C
  obtain ⟨r, e, _, hf, _, hs⟩ := P.central_quasitriangular
  exact ⟨P.oplaxMonad, P.bimonad (T := Monad.id C), P.central_hopf, r, e, hf, hs⟩

variable {C} (T : Monad C) [IsBimonad T]
  [T.toFunctor.Linear k] [PreservesFiniteColimits T.toFunctor]

/-- The ordinary coend of the category of modules exists even without
a finiteness or semisimplicity assumption on the module category. -/
theorem finiteModuleCoend [RigidCategory T.Algebra] :
    HasCoend (integrand (𝟭 T.Algebra) (𝟭 T.Algebra)) :=
  moduleCoend_exists (T := T) (centralizerRex k
    ⟨T.toFunctor, inferInstanceAs (PreservesFiniteColimits T.toFunctor), inferInstance⟩)

/-- The double of any right exact linear Hopf monad is a quasitriangular
Hopf monad. Its strict comparison with the centre is over the base. -/
theorem finiteDouble (h : Hopf T) :
    ∃ (D : Monad C) (_ : IsBimonad D), Hopf D ∧
      ∃ (r : RMatrix D) (e : IsoCat (Center T.Algebra) D.Algebra),
        e.functor ⋙ D.forget = Center.forget T.Algebra ⋙ T.forget ∧
        e.inverse ⋙ Center.forget T.Algebra ⋙ T.forget = D.forget ∧
        letI := r.braiding
        ∃ _ : e.functor.Braided, StrictMonoidal e.functor := by
  let := ((hopf_iff T).mp h).some
  let Q : Centralizer T.toFunctor := centralizerRex k
    ⟨T.toFunctor, inferInstanceAs (PreservesFiniteColimits T.toFunctor), inferInstance⟩
  let P := relative (T := T) Q
  let := P.matrix.braiding
  let : P.centerIsomorphism.functor.Braided := P.braided
  exact ⟨P.double, inferInstance, P.double_hopf, P.matrix, P.centerIsomorphism,
    P.over_base, P.inverse_over, P.braided,
    identity_of_separated (Cross.separated P.double) _ rfl P.strict_unit,
    fun V W => identity_of_separated (Cross.separated P.double) _ rfl (P.strict_tensor V W)⟩

end CatLib.HopfDouble
