/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:42:00 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Koszul
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Central actions and the Koszul symmetry of representations

A central group element gives a monoidal automorphism of the identity
of the action category. If it is an involution, its even and odd
projectors define the signed crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory
universe w

/-- Act by a central element on every group object. -/
def centralAction (V : Type*) [Category* V] {G : Type*} [Group G]
    (u : G) (hu : ∀ g, g * u = u * g) : 𝟭 (Action V G) ≅ 𝟭 (Action V G) :=
  NatIso.ofComponents (fun X => Action.mkIso (X.ρAut u).asIso fun g => by
    have e := congrArg X.ρ (hu g).symm
    rw [map_mul, map_mul] at e
    exact congrArg End.asHom e)
    (fun f => Action.hom_ext _ _ (f.comm u).symm)

instance centralAction_isMonoidal (V : Type*) [Category* V] [MonoidalCategory V]
    {G : Type*} [Group G] (u : G) (hu : ∀ g, g * u = u * g) :
    NatTrans.IsMonoidal (centralAction V u hu).hom where
  unit := by
    change 𝟙 _ ≫ _ = 𝟙 _
    rw [Category.id_comp]
    exact Action.hom_ext _ _ rfl
  tensor X Y := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact Action.hom_ext _ _ rfl

/-- A central element `u` with `u² = 1` gives parity `X ↦ ρ_X(u)`
on the category of group actions in any monoidal category. -/
def groupParity (V : Type*) [Category* V] [MonoidalCategory V] {G : Type*} [Group G]
    (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1) : Parity (Action V G) where
  app := (centralAction V u hu).hom.app
  natural f := (centralAction V u hu).hom.naturality f
  square X := Action.hom_ext _ _ (congrArg End.asHom (show X.ρ u * X.ρ u = 1 by
    rw [← map_mul, sq, map_one]))
  tensor X Y := Action.hom_ext _ _ rfl

/-- The symmetry on `Repₖ(G,u)`, with parity `ρ(u)` on every representation. -/
@[instance_reducible] def representationSymmetry (k : Type w) [Field k] [NeZero (2 : k)]
    {G : Type w} [Group G] (u : G) (hu : ∀ g, g * u = u * g) (sq : u * u = 1) :
    SymmetricCategory (FDRep k G) :=
  (groupParity (FGModuleCat k) u hu sq).koszul k

end CatLib.Tannaka
