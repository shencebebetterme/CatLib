/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:30:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Commutor
public import Mathlib.CategoryTheory.Pi.Basic

/-! # Pointwise tensor products of functors before coherence

For Mac Lane's iterates we want the initial tensor bifunctor, associator
and optional commutation and identity maps to act on natural transformations
without imposing any pentagon, hexagon or triangle yet.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] (A : TensorReassociation C)
  {E : Type*} [Category* E]

/-- Pointwise application of the bifunctor. -/
def tensorFunctors (F G : E ⥤ C) : E ⥤ C where
  obj X := A.tensor (F.obj X) (G.obj X)
  map f := A.map (F.map f) (G.map f)
  map_id X := by rw [F.map_id, G.map_id, A.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp, A.map_comp]

variable (E) in
/-- Reassociate functors and natural transformations pointwise. -/
def onFunctors : TensorReassociation (E ⥤ C) where
  tensor := A.tensorFunctors
  map f g := {
    app X := A.map (f.app X) (g.app X)
    naturality X Y u := by
      simp only [tensorFunctors, A.map_comp, f.naturality, g.naturality] }
  map_id F G := NatTrans.ext (funext fun X => A.map_id (F.obj X) (G.obj X))
  map_comp f g p q := NatTrans.ext (funext fun X =>
    A.map_comp (f.app X) (g.app X) (p.app X) (q.app X))
  α F G H := {
    app X := A.α (F.obj X) (G.obj X) (H.obj X)
    naturality X Y u := A.naturality (F.map u) (G.map u) (H.map u) }
  naturality f g h := NatTrans.ext (funext fun X => A.naturality (f.app X) (g.app X) (h.app X))

variable {A} (E)

theorem iso_onFunctors (i : ∀ X Y Z, IsIso (A.α X Y Z)) (F G H : E ⥤ C) :
    IsIso ((A.onFunctors E).α F G H) := by
  have : ∀ X : E, IsIso (((A.onFunctors E).α F G H).app X) :=
    fun X => i (F.obj X) (G.obj X) (H.obj X)
  exact NatIso.isIso_of_isIso_app _

theorem pentagon_onFunctors (h : ∀ Z, A.PentagonAt Z) (Z : E ⥤ C) :
    (A.onFunctors E).PentagonAt Z :=
  fun W X Y => NatTrans.ext (funext fun t => h (Z.obj t) (W.obj t) (X.obj t) (Y.obj t))

/-- The commutor acting on functors. -/
def Commutor.onFunctors (s : A.Commutor) : (A.onFunctors E).Commutor where
  β F G := NatIso.ofComponents (fun t => s.β (F.obj t) (G.obj t))
    fun f => s.natural (F.map f) (G.map f)
  natural f g := NatTrans.ext (funext fun t => s.natural (f.app t) (g.app t))

theorem Commutor.Involutive.onFunctors {s : A.Commutor} (h : s.Involutive) :
    (s.onFunctors E).Involutive :=
  fun F G => NatTrans.ext (funext fun t => h (F.obj t) (G.obj t))

theorem Commutor.Hexagon.onFunctors {s : A.Commutor} (h : s.Hexagon) :
    (s.onFunctors E).Hexagon :=
  fun F G H => NatTrans.ext (funext fun t => h (F.obj t) (G.obj t) (H.obj t))

variable {K : C} (L : A.tensorLeft K ≅ 𝟭 C)

/-- The left identity isomorphism for a constant functor. -/
def identityOnFunctors :
    (A.onFunctors E).tensorLeft ((Functor.const E).obj K) ≅ 𝟭 (E ⥤ C) :=
  NatIso.ofComponents (fun F => NatIso.ofComponents (fun t => L.app (F.obj t))
    (fun f => L.hom.naturality (F.map f)))
    (fun f => NatTrans.ext (funext fun t => L.hom.naturality (f.app t)))

theorem Commutor.Triangle.onFunctors {s : A.Commutor} (h : s.Triangle L) :
    (s.onFunctors E).Triangle (identityOnFunctors E L) :=
  fun F G => NatTrans.ext (funext fun t => h (F.obj t) (G.obj t))

end CatLib.TensorReassociation
