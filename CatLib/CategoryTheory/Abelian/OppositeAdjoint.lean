/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:53:30 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import Mathlib.CategoryTheory.Linear.Yoneda

/-! # An adjoint criterion with a fully faithful linear target model -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite
open scoped Classical
set_option maxHeartbeats 600000
universe l v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
set_option backward.isDefEq.respectTransparency false

/-- For a functor out of the opposite of a finite abelian category it
suffices to test linearity and colimits in a fully faithful target model.
Neither target is required to be abelian. -/
theorem leftAdjoint_of_opposite [FiniteAbelianCategory k C]
    {D E : Type*} [Category* D] [Category.{max l v} E] [Preadditive E] [Linear k E]
    (F : Cᵒᵖ ⥤ D) (U : D ⥤ E) [U.Full] [U.Faithful]
    [(F ⋙ U).Additive] [(F ⋙ U).Linear k] [PreservesFiniteColimits (F ⋙ U)]
    (fin : ∀ X Y, FiniteDimensional k ((F ⋙ U).obj X ⟶ U.obj Y)) : F.IsLeftAdjoint := by
  apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  funext Y
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  let R := F ⋙ U
  let H := (linearYoneda k E).obj (U.obj Y)
  let : PreservesFiniteLimits (H ⋙ forget _) :=
    inferInstanceAs (PreservesFiniteLimits (yoneda.obj (U.obj Y)))
  let : PreservesFiniteLimits H := preservesFiniteLimits_of_reflects_of_preserves H (forget _)
  let := preservesFiniteLimits_rightOp R
  let : R.rightOp.Linear k := { map_smul f r := Quiver.Hom.unop_inj (R.map_smul r f.op) }
  let V := R.rightOp ⋙ H
  let (X : C) : FiniteDimensional k (V.obj X) := fin (op X) Y
  let L := ModuleCat.of k (ULift.{l} k)
  let line (X : C) : (L ⟶ V.obj X) ≃ₗ[k] V.obj X :=
    ModuleCat.homLinearEquiv.trans
      ((ULift.moduleEquiv.arrowCongr (LinearEquiv.refl k _)).trans
        (LinearMap.ringLmapEquivSelf k k _))
  let (X : C) : FiniteDimensional k (L ⟶ V.obj X) :=
    Module.Finite.of_surjective (line X).symm.toLinearMap (line X).symm.surjective
  obtain ⟨T,⟨rep⟩⟩ := FiniteLeftAdjoint.corepresentable k V L
  let e (X : C) : (T ⟶ X) ≃ (R.obj (op X) ⟶ U.obj Y) :=
    rep.homEquiv.trans (line X).toEquiv
  have nat {X Z : C} (g : T ⟶ X) (f : X ⟶ Z) : e Z (g ≫ f) = R.map f.op ≫ e X g :=
    congrArg (line Z) (rep.homEquiv_comp f g)
  let a (X : Cᵒᵖ) : (F.obj X ⟶ Y) ≃ (R.obj X ⟶ U.obj Y) :=
    Equiv.ofBijective _ ⟨U.map_injective,U.map_surjective⟩
  let rep : (F.op ⋙ yoneda.obj Y).RepresentableBy (op T) := {
    homEquiv := fun {X} => Quiver.Hom.opEquiv.symm.trans
      ((e X.unop).trans (a X).symm)
    homEquiv_comp := by
      intro X Z f g
      apply (a X).injective
      change a X ((a X).symm (e _ (g.unop ≫ f.unop))) =
        U.map (F.map f ≫ (a Z).symm (e _ g.unop))
      rw [Equiv.apply_symm_apply,U.map_comp]
      change _ = R.map f ≫ a Z ((a Z).symm _)
      rw [Equiv.apply_symm_apply]
      exact nat g.unop f.unop }
  exact rep.isRepresentable
end CatLib
