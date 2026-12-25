/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:07:53 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.BasicBounds
public import Mathlib.RingTheory.Finiteness.Prod


/-! # The component bounds on finite sums of representables
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Triangle
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch

open ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

open CatLib.Kelly.Finite

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

attribute [local instance] action
variable [IsNoetherianRing R]

theorem Bounded.two {M N : V k R} (h : Bounded M) (g : Bounded N) : Bounded (M ⊞ N) := by
  constructor
  · have := h.finite
    have := g.finite
    exact Module.Finite.of_injective
      ((atTarget (biprod.fst (X := M) (Y := N))).prod (atTarget biprod.snd))
      (fun a b e => biprod.hom_ext _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
  · intro a ha
    apply biprod.hom_ext
    · rw [zero_comp]
      exact h.inj _ (by rw [← assoc,ha,zero_comp])
    · rw [zero_comp]
      exact g.inj _ (by rw [← assoc,ha,zero_comp])
  · obtain ⟨U,_,p,hp⟩ := h.bound
    obtain ⟨W,_,q,hq⟩ := g.bound
    refine ⟨ModuleCat.of k (U × W),inferInstanceAs (Module.Finite k (U × W)),
      (p.comp (Linear.rightComp _ _ biprod.fst)).prod (q.comp (Linear.rightComp _ _ biprod.snd)),
      fun b hb => ?_⟩
    obtain ⟨a,ha⟩ := hp (b ≫ biprod.fst) (congrArg Prod.fst hb)
    obtain ⟨c,hc⟩ := hq (b ≫ biprod.snd) (congrArg Prod.snd hb)
    exact ⟨biprod.lift a c,biprod.hom_ext _ _
      (by rw [assoc,biprod.lift_fst,ha]) (by rw [assoc,biprod.lift_snd,hc])⟩

theorem Bounded.sum {J : Type u} [Finite J] {M : J → V k R} (h : ∀ j, Bounded (M j)) :
    Bounded (⨁ M) := by
  classical
  let := Fintype.ofFinite J
  constructor
  · have (j : J) := (h j).finite
    exact Module.Finite.of_injective
      (LinearMap.pi (fun j => atTarget (biproduct.π M j)))
      (fun a b e => biproduct.hom_ext _ _ (fun j => congrFun e j))
  · intro a ha
    apply biproduct.hom_ext
    intro j
    rw [zero_comp]
    exact (h j).inj _ (by rw [← assoc,ha,zero_comp])
  · choose U t p hp using fun j => (h j).bound
    refine ⟨ModuleCat.of k (∀ j, U j),inferInstanceAs (Module.Finite k (∀ j, U j)),
      LinearMap.pi (fun j => (p j).comp (Linear.rightComp _ _ (biproduct.π M j))),fun b hb => ?_⟩
    choose a ha using fun j => hp j (b ≫ biproduct.π M j) (congrFun hb j)
    refine ⟨biproduct.lift a,biproduct.hom_ext _ _ fun j => ?_⟩
    rw [assoc,biproduct.lift_π,ha]

theorem bounded {M : V k R} (h : Sums (Y k R).obj M) : Bounded M := by
  induction h with
  | single A =>
    cases A
    · exact source_bounded k R
    · exact target_bounded k R
  | two _ _ a b => exact a.two b
  | sum _ _ h => exact Bounded.sum h

end CatLib.Kelly.Triangle
