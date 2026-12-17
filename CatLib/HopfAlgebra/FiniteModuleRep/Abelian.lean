/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:37:45 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import CatLib.CategoryTheory.Abelian.ConservativeFunctor
public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Finite limits and colimits of finite-dimensional representations

The algebra may be infinite dimensional and live in a different universe from
the representation spaces. On a finite diagram each algebra element acts by a
natural transformation. Applying the limit or colimit functor to this action
lifts the universal cone or cocone to representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

instance forget_obj_finite (X : FiniteModuleRep k A) : FiniteDimensional k ((forget k A).obj X) :=
  X.finite

instance : (forget k A).ReflectsIsomorphisms where
  reflects f hf := by
    let : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.comm).isIso_hom

/-- An intertwiner commutes with the two actions as a morphism of vector spaces. -/
theorem action_comm {X Y : FiniteModuleRep k A} (f : X ⟶ Y) (a : A) :
    f.hom ≫ ModuleCat.ofHom (Y.ρ a) = ModuleCat.ofHom (X.ρ a) ≫ f.hom :=
  ModuleCat.hom_ext (LinearMap.ext fun x => (f.comm a x).symm)

variable {J : Type} [SmallCategory J] (D : J ⥤ FiniteModuleRep k A)

/-- Each algebra element acts pointwise on a diagram of representations. -/
def diagramAction : A →ₗ[k] ((D ⋙ forget k A) ⟶ (D ⋙ forget k A)) where
  toFun a := {
    app := fun j => ModuleCat.ofHom ((D.obj j).ρ a)
    naturality := fun _ _ f => action_comm (D.map f) a }
  map_add' a b := NatTrans.ext (funext fun j => ModuleCat.hom_ext (map_add (D.obj j).ρ a b))
  map_smul' r a := NatTrans.ext (funext fun j => ModuleCat.hom_ext (map_smul (D.obj j).ρ r a))

/-- Any linear functor out of the diagram category transports the pointwise
action to a representation on its value. -/
def mapDiagramAction (F : (J ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k) [F.Additive] [F.Linear k] :
    A →ₐ[k] Module.End k (F.obj (D ⋙ forget k A)) :=
  AlgHom.ofLinearMap
    ((ModuleCat.homLinearEquiv.toLinearMap.comp (F.mapLinearMap k)).comp (diagramAction D))
    (by
      change (F.map (diagramAction D 1)).hom = _
      have h : diagramAction D 1 = 𝟙 _ :=
        NatTrans.ext (funext fun j => ModuleCat.hom_ext (map_one (D.obj j).ρ))
      rw [h, F.map_id]
      rfl)
    (fun a b => by
      change (F.map (diagramAction D (a * b))).hom = _
      have h : diagramAction D (a * b) = diagramAction D b ≫ diagramAction D a :=
        NatTrans.ext (funext fun j => ModuleCat.hom_ext (map_mul (D.obj j).ρ a b))
      rw [h, F.map_comp]
      rfl)

variable [FinCategory J]

section Limits

local instance lim_additive :
    (lim : (J ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k).Additive where
  map_add := by
    intros
    apply limit.hom_ext
    intro j
    simp [Preadditive.add_comp, Preadditive.comp_add]

local instance lim_linear :
    (lim : (J ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k).Linear k where
  map_smul f r := by
    apply limit.hom_ext
    intro j
    simp [Linear.smul_comp, Linear.comp_smul]

/-- The limit with the action induced on the underlying vector space. -/
def limitCone : Cone D where
  pt := {
    V := limit (D ⋙ forget k A)
    finite := by
      have (j : J) : Module.Finite k ((D ⋙ forget k A).obj j) := (D.obj j).finite
      exact Module.Finite.of_injective (limitSubobjectProduct (D ⋙ forget k A)).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
    ρ := mapDiagramAction D lim }
  π := {
    app := fun j => ⟨limit.π (D ⋙ forget k A) j, fun a x =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (limMap_π (diagramAction D a) j)) x⟩
    naturality := fun _ _ f => hom_ext (by simpa [Functor.const] using
      (limit.w (D ⋙ forget k A) f).symm) }

/-- A lift intertwines the actions since each of its projections does. -/
def limitConeIsLimit : IsLimit (limitCone D) where
  lift c := ⟨limit.lift _ ((forget k A).mapCone c), fun a x => by
    let l := limit.lift _ ((forget k A).mapCone c)
    suffices h : ModuleCat.ofHom (c.pt.ρ a) ≫ l = l ≫ limMap (diagramAction D a) from
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
    apply limit.hom_ext
    intro j
    dsimp only [l]
    rw [Category.assoc, Category.assoc, limit.lift_π, limMap_π, ← Category.assoc, limit.lift_π]
    exact (action_comm (c.π.app j) a).symm⟩
  fac c j := hom_ext (limit.lift_π ((forget k A).mapCone c) j)
  uniq c m hm := hom_ext (limit.hom_ext fun j =>
    (congrArg Hom.hom (hm j)).trans (limit.lift_π ((forget k A).mapCone c) j).symm)

variable (k A) in
instance forget_preservesFiniteLimits : PreservesFiniteLimits (forget k A) where
  preservesFiniteLimits _ _ _ := {
    preservesLimit := fun {D} =>
      preservesLimit_of_preserves_limit_cone (limitConeIsLimit D) (limit.isLimit _) }

theorem hasFiniteLimits : HasFiniteLimits (FiniteModuleRep k A) where
  out _ _ _ := { has_limit := fun D => ⟨⟨limitCone D, limitConeIsLimit D⟩⟩ }

end Limits

section Colimits

local instance colim_additive :
    (colim : (J ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k).Additive where
  map_add := by
    intros
    apply colimit.hom_ext
    intro j
    simp [Preadditive.add_comp, Preadditive.comp_add]

local instance colim_linear :
    (colim : (J ⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k).Linear k where
  map_smul f r := by
    apply colimit.hom_ext
    intro j
    simp [Linear.smul_comp, Linear.comp_smul]

/-- The colimit with the action induced on the underlying vector space. -/
def colimitCocone : Cocone D where
  pt := {
    V := colimit (D ⋙ forget k A)
    finite := by
      have (j : J) : Module.Finite k ((D ⋙ forget k A).obj j) := (D.obj j).finite
      exact Module.Finite.of_surjective (colimitQuotientCoproduct (D ⋙ forget k A)).hom
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    ρ := mapDiagramAction D colim }
  ι := {
    app := fun j => ⟨colimit.ι (D ⋙ forget k A) j, fun a x =>
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_colimMap (diagramAction D a) j).symm) x⟩
    naturality := fun _ _ f => hom_ext (by simpa [Functor.const] using
      (colimit.w (D ⋙ forget k A) f)) }

/-- A descent map intertwines the actions since its restrictions do. -/
def colimitCoconeIsColimit : IsColimit (colimitCocone D) where
  desc c := ⟨colimit.desc _ ((forget k A).mapCocone c), fun a x => by
    let l := colimit.desc _ ((forget k A).mapCocone c)
    suffices h : colimMap (diagramAction D a) ≫ l = l ≫ ModuleCat.ofHom (c.pt.ρ a) from
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
    apply colimit.hom_ext
    intro j
    dsimp only [l]
    rw [← Category.assoc, ← Category.assoc, colimit.ι_desc, ι_colimMap, Category.assoc,
      colimit.ι_desc]
    exact (action_comm (c.ι.app j) a).symm⟩
  fac c j := hom_ext (colimit.ι_desc ((forget k A).mapCocone c) j)
  uniq c m hm := hom_ext (colimit.hom_ext fun j =>
    (congrArg Hom.hom (hm j)).trans (colimit.ι_desc ((forget k A).mapCocone c) j).symm)

variable (k A) in
instance forget_preservesFiniteColimits : PreservesFiniteColimits (forget k A) where
  preservesFiniteColimits _ _ _ := {
    preservesColimit := fun {D} =>
      preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit D) (colimit.isColimit _) }

theorem hasFiniteColimits : HasFiniteColimits (FiniteModuleRep k A) where
  out _ _ _ := { has_colimit := fun D => ⟨⟨colimitCocone D, colimitCoconeIsColimit D⟩⟩ }

end Colimits

variable (k A) in
/-- Finite-dimensional representations of any algebra form an abelian category.
The exact forgetful functor reflects the coimage-image isomorphism. -/
instance abelian : Abelian (FiniteModuleRep k A) := by
  let := hasFiniteLimits (k := k) (A := A)
  let := hasFiniteColimits (k := k) (A := A)
  exact abelianOfConservativeFunctor (forget k A)

end CatLib.FiniteModuleRep
