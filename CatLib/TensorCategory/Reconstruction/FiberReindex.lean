/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:36:35 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.FiniteFiberFunctor

/-! # Reindexing a fiber functor by a linear tensor equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FiberFunctor

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe u

variable {k : Type u} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Linear k C] [MonoidalCategory C]
    [Abelian D] [Linear k D] [MonoidalCategory D]

/-- Pull a fiber functor back along a tensor equivalence. -/
def reindex (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k]
    (P : FiberFunctor k D) : FiberFunctor k C where
  F := e.functor ⋙ P.F
  fiber := by
    let := P.fiber.faithful
    let := P.fiber.linear
    let := P.fiber.preservesFiniteLimits
    let := P.fiber.preservesFiniteColimits
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      fun X => P.fiber.finite (e.functor.obj X)⟩

/-- Tensor equivalences induce a bijection on fiber functors up to monoidal
natural isomorphism. The forward map is precomposition with the equivalence. -/
def reindexClasses (k : Type u) [Field k] [Linear k C] [Linear k D]
    (e : C ≌ D) [e.functor.Monoidal] [e.functor.Linear k] :
    Classes k D ≃ Classes k C := by
  let := e.inverseMonoidal
  let : e.symm.functor.Monoidal := e.inverseMonoidal
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  exact {
    toFun := Quotient.map (reindex e) (fun _ _ h => MonoidallyIsomorphic.whiskerLeft h e.functor)
    invFun := Quotient.map (reindex e.symm) (fun _ _ h => MonoidallyIsomorphic.whiskerLeft h e.inverse)
    left_inv := by
      intro a
      induction a using Quotient.inductionOn with
      | _ P =>
        apply Quotient.sound
        have l : MonoidallyIsomorphic (𝟭 D ⋙ P.F) P.F :=
          ⟨P.F.leftUnitor, inferInstanceAs P.F.leftUnitor.hom.IsMonoidal⟩
        exact (MonoidallyIsomorphic.assoc e.inverse e.functor P.F).symm.trans
          (((MonoidallyIsomorphic.counit e).whiskerRight P.F).trans l)
    right_inv := by
      intro a
      induction a using Quotient.inductionOn with
      | _ P =>
        apply Quotient.sound
        have l : MonoidallyIsomorphic (𝟭 C ⋙ P.F) P.F :=
          ⟨P.F.leftUnitor, inferInstanceAs P.F.leftUnitor.hom.IsMonoidal⟩
        exact (MonoidallyIsomorphic.assoc e.functor e.inverse P.F).symm.trans
          (((MonoidallyIsomorphic.unit e).symm.whiskerRight P.F).trans l) }

end CatLib.FiberFunctor
