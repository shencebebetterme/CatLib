/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:03:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Yoneda
public import CatLib.CategoryTheory.Abelian.Watts.HomFrom


/-! # The covariant Hom criterion as an equivalence of categories
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Preadditive C]

open ModuleObjects

/-- Write a right action as a left action by the opposite ring. -/
def withRightAction (B : C) (ρ : S →+* (End B)ᵐᵒᵖ) : ModuleObjects ℤ Sᵐᵒᵖ C :=
  withAction B (((RingEquiv.opOp (End B)).symm).toRingHom.comp ρ.op)

/-- Read the left action by the opposite ring as a right action. -/
def action (B : ModuleObjects ℤ Sᵐᵒᵖ C) : S →+* (End B.obj)ᵐᵒᵖ :=
  B.ρ.toRingHom.op.comp (RingEquiv.opOp S).toRingHom

variable (S C)

/-- Precomposition by an intertwiner of right actions. -/
def coyoneda : (ModuleObjects ℤ Sᵐᵒᵖ C)ᵒᵖ ⥤ C ⥤ ModuleCat.{u} S where
  obj B := homFrom B.unop.obj (action B.unop)
  map {B D} f := {
    app X := ModuleCat.homEquiv.symm {
      toFun g := hom f.unop ≫ g
      map_add' g h := Preadditive.comp_add _ _ _ (hom f.unop) g h
      map_smul' a g := by
        change hom f.unop ≫ (B.unop.ρ (.op a)).asHom ≫ g =
          (D.unop.ρ (.op a)).asHom ≫ hom f.unop ≫ g
        rw [← assoc, ← assoc, comm f.unop] }
    naturality X Y g :=
      ModuleCat.hom_ext (LinearMap.ext fun x => (assoc (hom f.unop) x g).symm) }
  map_id B := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun g => id_comp g))
  map_comp f g := NatTrans.ext (funext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun h => assoc (hom g.unop) (hom f.unop) h))

variable {S C} {B D : (ModuleObjects ℤ Sᵐᵒᵖ C)ᵒᵖ}
  (η : (coyoneda S C).obj B ⟶ (coyoneda S C).obj D)

theorem coyoneda_app (X : C) (g : B.unop.obj ⟶ X) :
    η.app X g = η.app B.unop.obj (𝟙 B.unop.obj) ≫ g := by
  have h := congrArg (fun t => ModuleCat.Hom.hom t (𝟙 B.unop.obj)) (η.naturality g)
  change η.app X (𝟙 B.unop.obj ≫ g) = _ at h
  rwa [id_comp] at h

/-- Evaluation at the identity recovers the underlying intertwiner, in
the reverse direction for a covariant Hom functor. -/
def coyonedaPreimage : B ⟶ D :=
  Quiver.Hom.op (show D.unop ⟶ B.unop from
    ⟨η.app B.unop.obj (𝟙 B.unop.obj), fun a => by
      rw [← coyoneda_app]
      have h := map_smul (η.app B.unop.obj).hom a.unop
        (show ((coyoneda S C).obj B).obj B.unop.obj from 𝟙 B.unop.obj)
      change η.app B.unop.obj ((B.unop.ρ a).asHom ≫ 𝟙 B.unop.obj) = _ at h
      rw [comp_id] at h
      exact h.symm⟩)

variable (S C)

def coyonedaFullyFaithful : (coyoneda S C).FullyFaithful where
  preimage η := coyonedaPreimage η
  map_preimage η := NatTrans.ext (funext fun X =>
    ModuleCat.hom_ext (LinearMap.ext fun g => (coyoneda_app η X g).symm))
  preimage_map f := Quiver.Hom.unop_inj (ModuleObjects.ext (comp_id (hom f.unop)))

/-- Covariant Watts, on objects and all natural transformations. -/
def covariantEquivalence [HasLimits C] [WellPowered.{u} C] [HasCoseparator C]
    [HasZeroObject C] :
    (ModuleObjects ℤ Sᵐᵒᵖ C)ᵒᵖ ≌ (continuousProperty S C).FullSubcategory := by
  let J := (continuousProperty S C).lift (coyoneda S C)
    (fun B => homFrom_continuous B.unop.obj (action B.unop))
  have := (coyonedaFullyFaithful S C).full
  have := (coyonedaFullyFaithful S C).faithful
  have : J.EssSurj := ⟨fun G => by
    obtain ⟨B,ρ,⟨e⟩⟩ := (homFrom_iff G.obj).mp G.property
    exact ⟨op (withRightAction B ρ), ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩
  have : J.IsEquivalence := {}
  exact J.asEquivalence

end CatLib.Watts
