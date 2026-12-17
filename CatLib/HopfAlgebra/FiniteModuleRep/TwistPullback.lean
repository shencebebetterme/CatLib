/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:45:42 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistReconstruction

/-! # Recovering a twisted Hopf isomorphism from a fiber isomorphism

A tensor equivalence from representations of `A` to those of `H`,
identified over vector spaces after changing the tensorator by `J`,
pulls back the `H`-action to an isomorphism `H ≃ Aᴶ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BialgebraTwist
open CategoryTheory MonoidalCategory FiberEnd FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] (J : BialgebraTwist k A)
    (E : FiniteModuleRep k A ≌ FiniteModuleRep k H) [E.functor.Monoidal]
    (i : J.fiber.F ≅ E.functor ⋙ forget k H) [i.hom.IsMonoidal]

attribute [local instance] finiteAbelianOfLarge FiberEnd.bialgebra

/-- Pull back the reconstructed endomorphism algebra to the twisted forgetful functor. -/
def pullback :
    letI := TwistedBy.hopfAlgebra J.property
    H ≃ₐc[k] TwistedBy J.val := by
  letI := TwistedBy.hopfAlgebra J.property
  letI := twistMonoidal k A J.val J.property
  let : (show forget k A ≅ E.functor ⋙ forget k H from i).hom.IsMonoidal :=
    ‹i.hom.IsMonoidal›
  exact (endBialgEquivOfLarge k H).trans
    ((FiberEnd.pullbackBialgEquiv k (forget k A) (forget k H) E i).trans J.recovery.symm)

/-- The underlying algebra map, independently of the new coproduct. -/
def pullbackAlg : H ≃ₐ[k] A :=
  (endAlgEquivOfLarge k H).trans ((FiberEnd.pullback k (forget k A) (forget k H) E i).trans
    (endAlgEquivOfLarge k A).symm)

theorem pullback_eq (a : H) : (J.pullback E i a : A) = J.pullbackAlg E i a := rfl

omit [E.functor.Monoidal] [i.hom.IsMonoidal] in
/-- The fiber isomorphism intertwines individual actions. -/
theorem pullback_apply (a : H) (X : FiniteModuleRep k A) (x : X.V) :
    (i.hom.app X).hom (X.ρ (J.pullbackAlg E i a) x) =
      (E.functor.obj X).ρ a ((i.hom.app X).hom x) := by
  have he : endAlgEquivOfLarge k A (J.pullbackAlg E i a) =
      FiberEnd.pullback k (forget k A) (forget k H) E i (endAlgEquivOfLarge k H a) :=
    (endAlgEquivOfLarge k A).apply_symm_apply _
  rw [← endAlgEquivOfLarge_apply, he, ← endAlgEquivOfLarge_apply k H a]
  exact congrArg (fun f => ModuleCat.Hom.hom f x)
    (pullback_intertwine k (forget k A) (forget k H) E i (endAlgEquivOfLarge k H a) X)

omit [E.functor.Monoidal] [i.hom.IsMonoidal] in
/-- Intertwining on both legs, for an arbitrary tensor in the Hopf algebra. -/
theorem pullback_tensor (t : H ⊗[k] H) (X Y : FiniteModuleRep k A) (z : X.V ⊗[k] Y.V) :
    let e := (J.pullbackAlg E i).toLinearMap
    (i.hom.app X ⊗ₘ i.hom.app Y).hom (X.tensorAction Y (TensorProduct.map e e t) z) =
      (E.functor.obj X).tensorAction (E.functor.obj Y) t ((i.hom.app X ⊗ₘ i.hom.app Y).hom z) := by
  dsimp only
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul, tensorAction_tmul, tensorAction_tmul]
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      exact congrArg₂ (fun u v => u ⊗ₜ[k] v) (J.pullback_apply E i a X x)
        (J.pullback_apply E i b Y y)

end CatLib.BialgebraTwist
