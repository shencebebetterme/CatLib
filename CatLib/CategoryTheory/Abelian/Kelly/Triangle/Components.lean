/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:06:45 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Triangle.Category


/-! # The two components of a presheaf on the triangular category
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

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

abbrev V := Ambient k (Vertex k R)
abbrev Y := represent k (Vertex k R)
abbrev A := (Y k R).obj (T k R)
abbrev B := (Y k R).obj (S k R)

def arrow : S k R ⟶ T k R := (1 : R)
def u : B k R ⟶ A k R := (Y k R).map (arrow k R)
def scalar (r : R) : T k R ⟶ T k R := r

/-- The component at the target is an R-module. -/
@[instance_reducible] def action (M : V k R) : Module R (A k R ⟶ M) where
  smul r a := (Y k R).map (scalar k R r) ≫ a
  one_smul a := by
    change (Y k R).map (𝟙 _) ≫ a = a
    rw [(Y k R).map_id,id_comp]
  mul_smul r s a := by
    change _ = (Y k R).map (scalar k R r) ≫ (Y k R).map (scalar k R s) ≫ a
    rw [← Functor.map_comp_assoc]
    rfl
  smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  smul_zero _ := comp_zero
  add_smul r s a := by
    change (Y k R).map (scalar k R r + scalar k R s) ≫ a = _
    rw [Functor.map_add,Preadditive.add_comp]
    rfl
  zero_smul a := by
    change (Y k R).map 0 ≫ a = _
    rw [Functor.map_zero,zero_comp]

attribute [local instance] action

variable {k R} {M N : V k R}

def atTarget (f : M ⟶ N) : (A k R ⟶ M) →ₗ[R] (A k R ⟶ N) where
  toFun a := a ≫ f
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := assoc _ _ _

/-- The map induced by the distinguished arrow is injective, with
a finite module detecting the elements outside its image. -/
structure Bounded (M : V k R) : Prop where
  finite : Module.Finite R (A k R ⟶ M)
  inj : ∀ a : A k R ⟶ M, u k R ≫ a = 0 → a = 0
  bound : ∃ (Z : ModuleCat.{u} k) (_ : Module.Finite k Z) (p : (B k R ⟶ M) →ₗ[k] Z),
    ∀ b : B k R ⟶ M, p b = 0 → ∃ a : A k R ⟶ M, u k R ≫ a = b

/-- A kernel inherits the bound from its source because the target's
structure map is injective. -/
theorem Bounded.kernel [IsNoetherianRing R] (h : Bounded M) (g : Bounded N) (f : M ⟶ N) :
    Bounded (kernel f) := by
  constructor
  · have := h.finite
    exact Module.Finite.of_injective (atTarget (kernel.ι f)) (fun _ _ e => (cancel_mono _).mp e)
  · intro a ha
    apply (cancel_mono (kernel.ι f)).mp
    rw [zero_comp]
    exact h.inj _ (by rw [← assoc,ha,zero_comp])
  · obtain ⟨Z,_,p,hp⟩ := h.bound
    refine ⟨Z,inferInstance,p.comp (Linear.rightComp k _ (kernel.ι f)),fun b hb => ?_⟩
    obtain ⟨a,ha⟩ := hp (b ≫ kernel.ι f) hb
    have w : a ≫ f = 0 := g.inj _ (by rw [← assoc,ha,assoc,kernel.condition,comp_zero])
    refine ⟨kernel.lift _ a w,(cancel_mono (kernel.ι f)).mp ?_⟩
    rw [assoc,kernel.lift_ι,ha]

end CatLib.Kelly.Triangle
