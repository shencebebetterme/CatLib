/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:29:43 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.FusionCategory.Equivalence
public import CatLib.FusionCategory.Center.LagrangianTransport
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence

/-! # A pointed Morita witness in the universes of the source

Transporting the canonical Lagrangian algebra realizes a pointed partner as
right modules in the given center, which have the required morphism universe.
Finite sums of simple representatives then give a model in any object universe.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
universe u v w t

/-- A finite fusion category can be presented with objects in any universe:
a finite list of indices of simples represents each isomorphism class. -/
theorem FusionCategory.exists_equivalentModel (k : Type w) [Field k] (B : Type*) [Category.{v} B]
    [FusionCategory k B] : ∃ M : FusionModel.{t,v,w} k, ∃ e : M.carrier ≌ B,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let := SimpleClass.fintype k B
  let e := Fintype.equivFin (SimpleClass B)
  let I := ULift.{t} (Σ n : ℕ, Fin n → Fin (Fintype.card (SimpleClass B)))
  let obj (a : I) : B := ⨁ fun i : Fin a.down.1 => (e.symm (a.down.2 i)).rep
  let J := inducedFunctor obj
  let : J.EssSurj := ⟨fun X => by
    obtain ⟨n, V, ⟨iso⟩⟩ := (IsMultifusionCategory.semisimple (k := k) X).exists_rep_decomposition
    refine ⟨ULift.up ⟨n, e ∘ V⟩, ⟨?_⟩⟩
    exact biproduct.mapIso (fun j => eqToIso (congrArg SimpleClass.rep (e.symm_apply_apply (V j)))) ≪≫ iso.symm⟩
  let : J.IsEquivalence := {}
  let E := J.asEquivalence
  let := Monoidal.transport E.symm
  let : E.functor.Monoidal := inferInstanceAs (Monoidal.equivalenceTransported E.symm).inverse.Monoidal
  let : E.functor.Additive := inferInstanceAs (inducedFunctor obj).Additive
  let : E.functor.Linear k := inferInstanceAs (Functor.Linear k (inducedFunctor obj))
  let M : FusionModel.{t,v,w} k := {carrier := InducedCategory B obj, fusion := FusionCategory.ofMonoidalEquivalence k E}
  exact ⟨M, E, inferInstanceAs (Functor.Linear k E.functor), ⟨inferInstanceAs E.functor.Monoidal⟩⟩

/-- Any pointed center-equivalent partner, independently of its universe
levels, gives the usual group-theoretical predicate on C. -/
theorem groupTheoretical_of_pointedPartner {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {P : Type*} [Category* P] [FusionCategory k P] (pt : IsPointedTensorCategory (C := P))
    (centers : HaveEquivalentCenters k C P) : IsGroupTheoreticalFusion k C := by
  obtain ⟨Z⟩ := centers.nonempty_linearBraidedEquivalence
  let := FusionCategory.center k C
  let E := Z.symm
  let A := E.equiv.functor.mapCommMon.obj (CommMon.mk (canonicalAlgebra k P).X)
  let := RightModules.negativeFusion k A.X (transportedAlgebra_lagrangian E).1
  let : MonoidalCategory (RightModules A.X) := RightModules.negativeMonoidal A.X
  let F : P ≌ RightModules A.X := transportedAlgebraModules E
  let : F.functor.Monoidal := transportedAlgebraModulesMonoidal E
  let : F.functor.Linear k := transportedAlgebraModules_linear E
  have pointed : IsPointedTensorCategory (C := RightModules A.X) := by
    intro X _
    exact ((pt _ (simple_obj F.inverse X)).map F.functor).of_iso (F.counitIso.app X)
  obtain ⟨M, T, lin, ⟨mon⟩⟩ := FusionCategory.exists_equivalentModel.{v,w,u} k (RightModules A.X)
  let : T.functor.Monoidal := mon
  let : T.functor.Linear k := lin
  have pm : IsPointedTensorCategory (C := M.carrier) := fun X _ =>
    (isTensorInvertible_map_iff T.functor X).mp (pointed _ (simple_obj T.functor X))
  let : T.inverse.Monoidal := T.inverseMonoidal
  let U := F.trans T.symm
  let : U.functor.Monoidal := inferInstanceAs (F.functor ⋙ T.inverse).Monoidal
  let : U.functor.Linear k := inferInstanceAs ((F.functor ⋙ T.inverse).Linear k)
  let W := Z.trans (FusionCenter.braidedEquivalence (k := k) U)
  refine ⟨M, pm, W.equiv, ⟨W.braided⟩, ?_⟩
  intro X Y r f g t eq
  have ht : t = r • f + g := Center.ext _ _ eq
  rw [ht, W.equiv.functor.map_add, W.equiv.functor.map_smul]
  rfl

end CatLib
