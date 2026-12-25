/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:53:51 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Coefficient


/-! # The commuting input and output actions on F(R)

For a contravariant functor to S-modules, F(R) has two commuting
left actions. Lift the canonical comparison to S-modules.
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

variable (F : (ModuleCat.{u} R)ᵒᵖ ⥤ ModuleCat.{u} S) [F.Additive]

abbrev asGroups := F ⋙ forget₂ (ModuleCat S) AddCommGrpCat

abbrev bimodule := coefficient (asGroups F)

omit [F.Additive] in
theorem asGroups_continuous (h : Continuous F) : Continuous (asGroups F) := by
  rw [continuous_iff] at h ⊢
  infer_instance

/-- The original S-action is R-linear. -/
def scale (s : S) : bimodule F ⟶ bimodule F :=
  ModuleCat.homMk ((F.obj (op (regular R))).smul s).asHom fun a =>
    (ModuleCat.smul_naturality (F.map (rmul a).op) s).symm

theorem scale_apply (s : S) (x : F.obj (op (regular R))) : scale F s x = s • x := rfl

def outputAction : S →+* End (bimodule F) where
  toFun s := End.of (scale F s)
  map_zero' := End.ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    zero_smul S (show F.obj (op (regular R)) from x)))
  map_one' := End.ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    one_smul S (show F.obj (op (regular R)) from x)))
  map_add' s t := End.ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    add_smul s t (show F.obj (op (regular R)) from x)))
  map_mul' s t := End.ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    mul_smul s t (show F.obj (op (regular R)) from x)))

variable (h : Continuous F)

/-- The canonical Hom presentation with the original output action. -/
def moduleIso : F ≅ homTo (bimodule F) (outputAction F) := by
  let e := represent (asGroups F) (asGroups_continuous F h)
  have p (X : (ModuleCat.{u} R)ᵒᵖ) (s : S) :
      (e.app X).hom ≫ (((homTo (bimodule F) (outputAction F)).obj X).smul s).asHom =
        ((F.obj X).smul s).asHom ≫ (e.app X).hom := by
    apply AddCommGrpCat.ext
    intro x
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun y => ?_
    let A := X.unop
    change scale F s ((show A ⟶ bimodule F from e.hom.app (op A) x) y) =
      (show A ⟶ bimodule F from e.hom.app (op A) (s • (show F.obj X from x))) y
    dsimp only [e]
    rw [represent_apply, represent_apply]
    exact (map_smul (F.map (ModuleEilenbergWatts.element y).op).hom s
      (show F.obj X from x)).symm
  exact NatIso.ofComponents (fun X => ModuleCat.isoMk (e.app X) (p X))
    (by
      intro X Y f
      apply (forget₂ (ModuleCat S) AddCommGrpCat).map_injective
      exact e.hom.naturality f)

theorem moduleIso_apply (X : ModuleCat.{u} R) (x : F.obj (op X)) (y : X) :
    (show X ⟶ bimodule F from (moduleIso F h).hom.app (op X) x) y =
      F.map (ModuleEilenbergWatts.element y).op x :=
  represent_apply (asGroups F) (asGroups_continuous F h) X x y

theorem moduleIso_iff :
    Continuous F ↔ Nonempty (F ≅ homTo (bimodule F) (outputAction F)) :=
  ⟨fun h => ⟨moduleIso F h⟩, fun e => (contravariant F).mpr ⟨_,_,e⟩⟩

end CatLib.Watts
