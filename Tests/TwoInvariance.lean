/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:11:57 +08:00
-/
import CatLib.TwoCategory.Center.Invariance
import CatLib.TwoCategory.Morita.Ordered.Center.Gray

open CategoryTheory CatLib.TwoCategory CatLib.TwoCategory.HigherCenter

variable {G H P K : Type*} [Group G] [Group H] [AddCommGroup K] (B : Bitorsor G H P) (p : P)

example (X Y : Z₁ G K) :
    let F := (B.braidedCenters p K).equiv.functor
    Centralizes (F.obj X) (F.obj Y) ↔ Centralizes X Y :=
  transport_centralizes (B.iso p) X Y

example (X Y Z : Z₁ G K) :
    let F := (B.braidedCenters p K).equiv.functor
    HEq (F.map₂Iso (hexagons.R X Y Z)) (hexagons.R (F.obj X) (F.obj Y) (F.obj Z)) :=
  (B.braidedCenters p K).hexagonR X Y Z

example (K : Type*) [AddCommGroup K] :
    (B.braidedCenters p K).equiv.functor.comp (transport (B.iso p).symm K) = Pseudofunctor.id _ :=
  transport_inverse _ _

#print axioms transport_R
#print axioms transport_S
#print axioms Bitorsor.braidedCenters
#print axioms transport_centralizes
#print axioms transport_transparent
#print axioms Gray.Thin.bundle
#print axioms Gray.Ordered.Alg.braidedCenterEquivalence
