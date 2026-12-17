/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:15:30 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Basic

/-! # Strictness of the module bicategory

The unitors and associators of module functors act on each object by the
identity. A transformation over the identity already identifies the two
lineators, so the corresponding isomorphisms are equality isomorphisms.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

namespace ModuleFunctor
open MonoidalCategory MonoidalLeftAction

variable {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Category* N] [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- When the underlying functors agree, a module transformation over
their equality forces equality of the two module functors. -/
theorem eq_of_over_eq {F G : ModuleFunctor C M N} (u : F ⟶ G)
    (e : F.toFunctor = G.toFunctor) (h : u.hom = eqToHom e) : F = G := by
  cases F
  rename_i F l
  cases G
  rename_i G r
  change F = G at e
  subst G
  have line (X : C) (m : M) :
      (letI := l; Functor.LeftLinear.μₗIso F X m) =
        (letI := r; Functor.LeftLinear.μₗIso F X m) := by
    apply Iso.ext
    have t := u.comm X m
    rw [h] at t
    simpa only [eqToHom_refl, NatTrans.id_app, actionHomRight_id, Category.comp_id,
      Category.id_comp] using t
  obtain @⟨⟨μ, _, _, _, _⟩, ⟨δ, _, _, _, _⟩, _, _⟩ := l
  obtain @⟨⟨μ', _, _, _, _⟩, ⟨δ', _, _, _, _⟩, _, _⟩ := r
  have hm : μ = μ' := funext fun X => funext fun m => congrArg Iso.hom (line X m)
  have hd : δ = δ' := funext fun X => funext fun m => congrArg Iso.inv (line X m)
  subst μ' δ'
  rfl

end ModuleFunctor

namespace TwoCategory.ModCat
open Bicategory
universe v u w t
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] {M N : ModCat.{v,u} k C}

private theorem over_eq {F G : M ⟶ N} (i : F ≅ G) (e : F.obj.toFunctor = G.obj.toFunctor)
    (h : i.hom.hom.hom = eqToHom e) : ∃ p : F = G, i = eqToIso p := by
  have a : F.obj = G.obj := ModuleFunctor.eq_of_over_eq i.hom.hom e h
  have p : F = G := by cases F; cases G; congr
  subst G
  refine ⟨rfl, Iso.ext ?_⟩
  exact ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext h)

/-- Module functors compose strictly. The underlying action on objects
and arrows is ordinary composition and lineators agree by naturality. -/
instance strict : Strict (ModCat.{v,u} k C) where
  id_comp F := (over_eq (λ_ F) rfl rfl).choose
  comp_id F := (over_eq (ρ_ F) rfl rfl).choose
  assoc F G H := (over_eq (α_ F G H) rfl rfl).choose
  leftUnitor_eqToIso F := (over_eq (λ_ F) rfl rfl).choose_spec
  rightUnitor_eqToIso F := (over_eq (ρ_ F) rfl rfl).choose_spec
  associator_eqToIso F G H := (over_eq (α_ F G H) rfl rfl).choose_spec

end TwoCategory.ModCat
end CatLib
