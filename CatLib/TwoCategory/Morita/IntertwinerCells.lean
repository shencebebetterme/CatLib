/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:24:07 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Intertwiner

/-! # Modifications and bimodule transformations

A modification between two pseudonatural transformations on a delooping
is determined by one component. Its naturality is precisely the second
lineator square of a bimodule transformation. This gives a fully faithful
functor on the whole category of intertwiners.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Morita.Actions
open CategoryTheory Bicategory Pseudofunctor StrongTrans MonoidalOpposite
open MonoidalCategory.MonoidalLeftAction
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

section
variable {D E : Type*} [Bicategory D] [Bicategory E] {P Q : D ⥤ᵖ E}
    {η θ : P ⟶ Q} {x y : D}

/-- The modification square can equivalently be read using inverse comparisons. -/
theorem modification_iff (f : x ⟶ y) (u : η.app x ⟶ θ.app x) (v : η.app y ⟶ θ.app y) :
    P.map f ◁ v ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ u ▷ Q.map f ↔
    (η.naturality f).inv ≫ P.map f ◁ v = u ▷ Q.map f ≫ (θ.naturality f).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Iso.inv_comp_eq]

end

universe w v u t d e
variable {k : Type w} [Field k] {A : Type t} [Category.{v} A] [MonoidalCategory A]
    {C : Type e} [Category.{d} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    (P Q : Actions.{w,v,u,t,d,e} k C A)
local notation "pt" => MonoidalSingleObj.star A

/-- Evaluate a pseudonatural transformation and its modifications. -/
def intertwiners :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    (P ⟶ Q) ⥤ BimoduleFunctor C A P.base Q.base := by
  letI := P.rightAction
  letI := Q.rightAction
  letI := P.bimodule
  letI := Q.bimodule
  refine {
    obj := fun η => intertwiner η
    map := fun {η θ} Γ => ⟨(Γ.as.app pt).hom.hom, (Γ.as.app pt).hom.comm, ?_⟩
    map_id := fun _ => BimoduleFunctor.Hom.ext rfl
    map_comp := fun _ _ => BimoduleFunctor.Hom.ext rfl }
  intro a m
  have h := (modification_iff (η := η) (θ := θ) (x := pt) (y := pt)
    a.unmop (Γ.as.app pt) (Γ.as.app pt)).mp (Γ.as.naturality a.unmop)
  exact congrArg (fun t => t.hom.hom.app m) h

/-- The unique component determines the modification. -/
instance intertwiners_faithful :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    (intertwiners P Q).Faithful := by
  let := P.rightAction
  let := Q.rightAction
  let := P.bimodule
  let := Q.bimodule
  constructor
  intro η θ Γ Δ h
  apply StrongTrans.homCategory.ext
  intro x
  cases x
  exact ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (congrArg BimoduleFunctor.Hom.hom h))

/-- A bimodule transformation lifts to a modification by the inverse
form of its right module square. -/
instance intertwiners_full :
    letI := P.rightAction
    letI := Q.rightAction
    letI := P.bimodule
    letI := Q.bimodule
    (intertwiners P Q).Full := by
  let := P.rightAction
  let := Q.rightAction
  let := P.bimodule
  let := Q.bimodule
  constructor
  intro η θ f
  let u : η.app pt ⟶ θ.app pt := ObjectProperty.homMk ⟨f.hom, f.left⟩
  let Γ : η ⟶ θ := ⟨{
    app := fun x => by cases x; exact u
    naturality := by
      intro x y a
      cases x
      cases y
      apply (modification_iff (η := η) (θ := θ) a u u).mpr
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      apply NatTrans.ext
      funext m
      exact f.right (mop a) m }⟩
  exact ⟨Γ, BimoduleFunctor.Hom.ext rfl⟩

end CatLib.TwoCategory.Morita.Actions
