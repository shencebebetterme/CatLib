/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:19:43 +08:00
-/
module

public import CatLib.TensorCategory.Center.MixedProduct

/-! # Relative products of exact Morita representatives

The product exists with a prescribed target exactly when center transport
is the composite. This gives existence by realization of braided equivalences
and identifies the product on classes in both directions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open MonoidallyIsomorphic
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem MonoidallyIsomorphic.cancelEquivalence {A B T : Type*}
    [Category* A] [Category* B] [Category* T]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory T]
    (e : A ≌ B) [e.functor.Monoidal] {F G : B ⥤ T} [F.Monoidal] [G.Monoidal]
    (h : MonoidallyIsomorphic (e.functor ⋙ F) (e.functor ⋙ G)) :
    MonoidallyIsomorphic F G := by
  let := e.inverseMonoidal
  have a (L : B ⥤ T) [L.Monoidal] : MonoidallyIsomorphic (e.inverse ⋙ e.functor ⋙ L) L :=
    (assoc _ _ _).symm.trans <| ((counit e).whiskerRight L).trans
      ⟨L.leftUnitor, inferInstanceAs L.leftUnitor.hom.IsMonoidal⟩
  exact (a F).symm.trans ((h.whiskerLeft e.inverse).trans (a G))

universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]

namespace MoritaModule

/-- A comparison of center transports suffices to construct a universal
pairing on the prescribed representatives, including both outer actions. -/
theorem product_of_transport (M : MoritaModule k C D) (N : MoritaModule k D E)
    (P : MoritaModule k C E) (h : P.transport.Isomorphic (M.transport.trans N.transport)) :
    Nonempty (BimoduleTensorProduct.{v,max u v} k C D E M.carrier N.carrier P.carrier) := by
  obtain ⟨L,⟨G⟩⟩ := M.mixed_realization P
  let T := M.mixedProduct.{u,v,max u v} P L G
  have b := MoritaClasses.transport_product M L P T
  have j : MonoidallyIsomorphic (M.transport.equiv.functor ⋙ N.transport.equiv.functor)
      (M.transport.equiv.functor ⋙ L.transport.equiv.functor) :=
    MonoidallyIsomorphic.trans (G := P.transport.equiv.functor) (MonoidallyIsomorphic.symm h) b
  obtain ⟨K⟩ := N.transport_injective L (cancelEquivalence M.transport.equiv j)
  let I := BimoduleCategoryEquivalence.refl C D M.carrier
  let : I.functor.toFunctor.Linear k := ModuleFunctor.linearOfAction k I.functor.toModuleFunctor
  let : K.functor.toFunctor.Linear k := ModuleFunctor.linearOfAction k K.functor.toModuleFunctor
  exact ⟨T.ofSourceEquivalence I K⟩

/-- Existence of the relative tensor product within the class of exact
Morita bimodules over an algebraically closed field. -/
theorem exists_product (M : MoritaModule k C D) (N : MoritaModule k D E) :
    ∃ P : MoritaModule k C E,
      Nonempty (BimoduleTensorProduct.{v,max u v} k C D E M.carrier N.carrier P.carrier) := by
  obtain ⟨P,h⟩ := transport_surjective (M.transport.trans N.transport)
  exact ⟨P,M.product_of_transport N P h⟩

end MoritaModule

namespace MoritaClasses

/-- The group law on equivalence classes is precisely relative tensor product. -/
theorem mul_eq_iff_product (M N P : MoritaModule k C C) :
    ofModule k C M * ofModule k C N = ofModule k C P ↔
      Nonempty (BimoduleTensorProduct.{v,max u v} k C C C M.carrier N.carrier P.carrier) := by
  refine ⟨fun h => M.product_of_transport N P ?_,fun ⟨T⟩ => mul_of_product M N P T⟩
  have b := congrArg (brauerPicard k C) h
  rw [map_mul,brauerPicard_mk,brauerPicard_mk,brauerPicard_mk,← mul_inv_rev,
    BraidedAutEquivClass.of_mul,inv_inj] at b
  exact BraidedAutEquivClass.of_eq_iff.mp b.symm

end MoritaClasses
end CatLib
