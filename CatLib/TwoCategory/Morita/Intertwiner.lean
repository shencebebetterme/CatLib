/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:22:33 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Actions
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Intertwiners between weak actions

For weak right `A`-actions in `ModCat k C`, a pseudonatural transformation
has a left module functor as its component at the single object. The
inverse of its naturality isomorphism gives the right lineator. The
pseudonaturality equations for a composite and an identity give the
two right module axioms. Mixed interchange follows because naturality
is an isomorphism of left module functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita.Actions
open CategoryTheory Bicategory Pseudofunctor StrongTrans
open MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
open MonoidalOpposite
open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

section
variable {D E : Type*} [Bicategory D] [Bicategory E] {P Q : D ⥤ᵖ E} (η : P ⟶ Q)
    {x y z : D}

/-- Naturality of the inverse comparison. -/
theorem naturality_square {a b : x ⟶ y} (f : a ⟶ b) :
    η.app x ◁ Q.map₂ f ≫ (η.naturality b).inv =
      (η.naturality a).inv ≫ P.map₂ f ▷ η.app y := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← η.naturality_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse comparison commutes with compositors. -/
theorem comp_square (a : x ⟶ y) (b : y ⟶ z) :
    (η.naturality (a ≫ b)).inv ≫ (P.mapComp a b).hom ▷ η.app z =
      η.app x ◁ (Q.mapComp a b).hom ≫ (α_ _ _ _).inv ≫
        (η.naturality a).inv ▷ Q.map b ≫ (α_ _ _ _).hom ≫
        P.map a ◁ (η.naturality b).inv ≫ (α_ _ _ _).inv := by
  rw [η.naturality_comp_inv]
  simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.comp_id]

/-- The inverse comparison commutes with identity constraints. -/
theorem unit_square (x : D) :
    η.app x ◁ (Q.mapId x).hom =
      (η.naturality (𝟙 x)).inv ≫ (P.mapId x).hom ▷ η.app x ≫
        (λ_ (η.app x)).hom ≫ (ρ_ (η.app x)).inv := by
  rw [Iso.eq_inv_comp, η.naturality_id]

end

universe w v u t d e
variable {k : Type w} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {C : Type e} [Category.{d} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    {P Q : Actions.{w,v,u,t,d,e} k C A}
local notation "pt" => MonoidalSingleObj.star A

theorem rightAssoc (P : Actions.{w,v,u,t,d,e} k C A) (a b : A) (m : P.base) :
    letI := P.rightAction
    (αᵣ m a b).hom = (P.mapComp a b).hom.hom.hom.app m := by
  let := P.rightAction
  change ((P.mapComp a b).hom.hom.hom.app m ≫ 𝟙 _) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.comp_id]

theorem rightUnit (P : Actions.{w,v,u,t,d,e} k C A) (m : P.base) :
    letI := P.rightAction
    (ρᵣ[A] m).hom = (P.mapId pt).hom.hom.hom.app m := by
  let := P.rightAction
  change ((P.mapId pt).hom.hom.hom.app m ≫ 𝟙 _) ≫ 𝟙 _ = _
  rw [Category.comp_id, Category.comp_id]

variable (η : P ⟶ Q)
/-- The underlying linear functor on module categories. -/
abbrev component : P.base.carrier ⥤ Q.base.carrier := (η.app pt).obj.toFunctor
local notation "U" => component η

/-- The right lineator is the inverse pseudonaturality comparison evaluated
on each object. We use left linearity for the reversed monoidal category. -/
@[instance_reducible] def intertwinerLax :
    letI := P.rightAction
    letI := Q.rightAction
    (U).LaxLeftLinear Aᴹᵒᵖ := by
  letI := P.rightAction
  letI := Q.rightAction
  refine {
    μₗ := fun a m => (η.naturality a.unmop).inv.hom.hom.app m
    μₗ_naturality_left := ?_
    μₗ_naturality_right := ?_
    μₗ_associativity := ?_
    μₗ_unitality := ?_ }
  · intro a b f m
    have h := naturality_square η (x := pt) (y := pt) (a := a.unmop) (b := b.unmop) f.unmop
    exact congrArg (fun t => t.hom.hom.app m) h
  · intro a m n f
    exact (η.naturality a.unmop).inv.hom.hom.naturality f
  · intro a b m
    have h := congrArg (fun t => t.hom.hom.app m)
      (comp_square η (x := pt) (y := pt) (z := pt) b.unmop a.unmop)
    change (η.naturality (MonoidalCategory.tensorObj b.unmop a.unmop)).inv.hom.hom.app m ≫
      (U).map ((P.mapComp b.unmop a.unmop).hom.hom.hom.app m) =
      (Q.mapComp b.unmop a.unmop).hom.hom.hom.app ((U).obj m) ≫ 𝟙 _ ≫
      (Q.map a.unmop).obj.toFunctor.map ((η.naturality b.unmop).inv.hom.hom.app m) ≫ 𝟙 _ ≫
      (η.naturality a.unmop).inv.hom.hom.app ((P.map b.unmop).obj.toFunctor.obj m) ≫ 𝟙 _ at h
    rw [Category.id_comp, Category.id_comp, Category.comp_id,
      ← rightAssoc P, ← rightAssoc Q] at h
    exact h
  · intro m
    have h := congrArg (fun t => t.hom.hom.app m) (unit_square η pt)
    change (Q.mapId pt).hom.hom.hom.app ((U).obj m) =
      (η.naturality (𝟙 pt)).inv.hom.hom.app m ≫
      (U).map ((P.mapId pt).hom.hom.hom.app m) ≫ 𝟙 _ ≫ 𝟙 _ at h
    rw [Category.id_comp, Category.comp_id, ← rightUnit P, ← rightUnit Q] at h
    exact h

/-- The one-object component, equipped with both coherent module structures. -/
def intertwiner :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    BimoduleFunctor C A P.base Q.base := by
  letI := P.rightAction
  letI := Q.rightAction
  letI := P.bimodule
  letI := Q.bimodule
  letI := intertwinerLax η
  let (a : Aᴹᵒᵖ) (m : P.base) :
      IsIso (Functor.LaxLeftLinear.μₗ (U) a m) := by
    let F := (rightExactModuleFunctor C P.base Q.base k).ι ⋙ ModuleFunctor.forget
    exact Iso.isIso_inv ((F.mapIso (η.naturality a.unmop)).app m)
  refine { toModuleFunctor := (η.app pt).obj
           rightLinear := ModuleInternalHom.leftLinearOfIsIso (C := Aᴹᵒᵖ) _
           interchange := ?_ }
  intro X m a
  have h := (η.naturality (a := pt) (b := pt) a).inv.hom.comm X m
  exact (Category.assoc _ _ _).symm.trans h

end CatLib.TwoCategory.Morita.Actions
