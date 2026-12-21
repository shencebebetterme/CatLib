/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:43:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExtensionMonoidal

/-! # Precomposition by a lifted endofunctor commutes with restriction -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] endofunctorMonoidalCategory
open Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A B M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [MonoidalLeftAction B N]
    (i : A ⥤ B) [i.Monoidal]

variable (I : letI := RestrictAction.action i N; RightExactModuleFunctor A M N k)
local notation "D" => DualModuleCategory A M k
local notation "E" => DualModuleCategory B N k
set_option quotPrecheck false
local notation "J" => (letI := RestrictAction.action i N; I.obj.toFunctor)
variable [(orbit i I).IsEquivalence]
    {P : Type*} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction B P]
local notation "K" => RightExactModuleFunctor B N P k
local notation "L" => lift i I
local notation "R" => letI := RestrictAction.action i N; RestrictAction.restrictionExact i N P k ⋙ precompose P I

/-- Restrict a composite of an extended endofunctor and a module functor
out of N. It is the original endofunctor followed by the restricted functor. -/
def restrictPair (X : D) (G : K) :
    letI := RestrictAction.action i P
    (R).obj ((precompose P ((L).obj X).unmop).obj G) ≅
      (precompose P X.unmop).obj ((R).obj G) := by
  let := RestrictAction.action i N
  let := RestrictAction.action i P
  let H := ((L).obj X).unmop
  let U := (RestrictAction.restrictionExact i N N k).obj H
  let V := (RestrictAction.restrictionExact i N P k).obj G
  let e : (postcompose N V).obj U ≅
      (RestrictAction.restrictionExact i N P k).obj ((precompose P H).obj G) :=
    ObjectProperty.isoMk _ (RestrictAction.compIso i H.obj G.obj)
  exact (precompose P I).mapIso e.symm ≪≫ (compAssoc I U V).symm ≪≫
    (postcompose M V).mapIso ((comparison i I).app X) ≪≫ compAssoc X.unmop I V

theorem restrictPair_app (X : D) (G : K) (m : M) :
    letI := RestrictAction.action i P
    (restrictPair i I X G).hom.hom.hom.app m =
      G.obj.toFunctor.map (atSlice i I X m).hom := by
  let := RestrictAction.action i P
  change 𝟙 _ ≫ 𝟙 _ ≫ G.obj.toFunctor.map (atSlice i I X m).hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The comparison is natural in both the dual object and the parameter. -/
theorem restrictPair_natural {X Y : D} {G H : K} (f : X ⟶ Y) (g : G ⟶ H) (m : M) :
    letI := RestrictAction.action i P
    (G.obj.toFunctor.map (((L).map f).unmop.hom.hom.app ((J).obj m)) ≫
      g.hom.hom.app (((L).obj Y).unmop.obj.toFunctor.obj ((J).obj m))) ≫
      (restrictPair i I Y H).hom.hom.hom.app m =
    (restrictPair i I X G).hom.hom.hom.app m ≫
      G.obj.toFunctor.map ((J).map (f.unmop.hom.hom.app m)) ≫
      g.hom.hom.app ((J).obj (Y.unmop.obj.toFunctor.obj m)) := by
  let := RestrictAction.action i P
  rw [restrictPair_app,restrictPair_app,Category.assoc,← g.hom.hom.naturality,
    ← Category.assoc,← CategoryTheory.Functor.map_comp,natural,
    CategoryTheory.Functor.map_comp,Category.assoc]

open scoped CategoryTheory.Prod
variable {Q X : Type*} [Category* Q] [Category* X]

/-- The family (q,x) ↦ K(x) ∘ G(q) of module functors. -/
def pair (G : Q ⥤ E) (V : X ⥤ K) : Q × X ⥤ K :=
  ((G ⋙ unmopFunctor _).prod V) ⋙
    Functor.uncurry.obj (RightExactModuleFunctor.composition k B N N P).flip

/-- Restrict the whole family along the slice I. -/
def pairIso (G : Q ⥤ D) (V : X ⥤ K) :
    letI := RestrictAction.action i P
    pair (G ⋙ (L)) V ⋙ (R) ≅ pair G (V ⋙ (R)) := by
  let := RestrictAction.action i P
  refine NatIso.ofComponents (fun p => restrictPair i I (G.obj p.1) (V.obj p.2)) ?_
  intro p q f
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact restrictPair_natural i I (G.map f.1) (V.map f.2) m

/-- A change of the parameter family gives a comparison natural in both
variables of the pair. -/
def pairCongr (G : Q ⥤ E) {V W : X ⥤ K} (z : V ≅ W) :
    pair G V ≅ pair G W :=
  Functor.isoWhiskerRight (NatIso.prod (Iso.refl (G ⋙ unmopFunctor _)) z)
    (Functor.uncurry.obj (RightExactModuleFunctor.composition k B N N P).flip)

end CatLib.ExtensionLift
