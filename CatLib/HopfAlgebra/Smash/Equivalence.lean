/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:42:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.Restriction
public import CatLib.HopfAlgebra.Smash.Extension

/-! # Internal modules and smash-product representations (EGNO 7.8.32(ii)) -/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory MonoidalCategory MonObj MonoidalLeftAction FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
    {A : FiniteModuleRep k H} [MonObj A] {B : Type*} [Ring B] [Algebra k B]
    (s : SmashProductPresentation A B)

variable {X Y : FiniteModuleRep k B}

/-- Compatibility with A, read from the square of module morphisms. -/
theorem comm_left (f : s.toInternal.obj X ⟶ s.toInternal.obj Y) (a : A.V) (x : X.V) :
    f.f.hom.hom (X.ρ (s.left a) x) = Y.ρ (s.left a) (f.f.hom.hom x) :=
  congrArg (fun u : tensor A ((restrict k s.right).obj X) ⟶ (restrict k s.right).obj Y =>
    u.hom.hom (a ⊗ₜ[k] x)) f.h.symm

/-- Commuting with both factors suffices to intertwine their smash product. -/
theorem comm (f : s.toInternal.obj X ⟶ s.toInternal.obj Y) (b : B) (x : X.V) :
    f.f.hom.hom (X.ρ b x) = Y.ρ b (f.f.hom.hom x) := by
  induction b using s.induction with
  | product a h =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, s.comm_left f]
    exact congrArg (Y.ρ (s.left a)) (f.f.comm h x)
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

instance full : s.toInternal.Full where
  map_surjective {_ _} f := ⟨⟨f.f.hom, s.comm f⟩, rfl⟩

instance faithful : s.toInternal.Faithful where
  map_injective {X Y} _ _ eq := FiniteModuleRep.Hom.ext
    (congrArg (fun t : s.toInternal.obj X ⟶ s.toInternal.obj Y => t.f.hom) eq)

/-- Extending and then restricting an action fixes the underlying vector space. -/
def extendIso (P : LeftActionModules (FiniteModuleRep k H) A) :
    s.toInternal.obj (s.extend P) ≅ P := by
  let e : (s.toInternal.obj (s.extend P)).A ≅ P.A :=
    FiniteModuleRep.isoMk (Iso.refl P.A.V) fun h x =>
      LinearMap.congr_fun (s.extendLinear_right P h) x
  refine Monad.Algebra.isoMk e ?_
  apply FiniteModuleRep.Hom.ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a x
  exact (LinearMap.congr_fun (s.extendLinear_left P a) x).symm

instance essSurj : s.toInternal.EssSurj where
  mem_essImage P := ⟨s.extend P, ⟨s.extendIso P⟩⟩

instance isEquivalence : s.toInternal.IsEquivalence where

/-- The equivalence leaves the vector space unchanged and restricts along
the two canonical inclusions into the smash product. -/
def moduleEquivalence : FiniteModuleRep k B ≌ LeftActionModules (FiniteModuleRep k H) A :=
  s.toInternal.asEquivalence

end CatLib.SmashProductPresentation
