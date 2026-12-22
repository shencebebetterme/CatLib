/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:59:11 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Points
public import CatLib.CategoryTheory.LinearAdjunction
public import CatLib.CategoryTheory.Abelian.TensorCoefficient
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint

/-! # Morphisms into the internal Hom and preservation by linear right adjoints -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Preadditive
variable {k : Type u} [Field k] {H : Type u} [Ring H] [Algebra k H]
  {D : Type*} [Category* D] [Abelian D] [Linear k D]
namespace Points
variable {V : FiniteModuleRep k H} {X : D} {a : H →ₗ[k] (X ⟶ X)} (P : Points V a)

theorem ext {Y : D} {f g : Y ⟶ P.obj} (w : ∀ v, f ≫ P.eval v = g ≫ P.eval v) :
    f = g := by
  let b := (Linear.leftComp k X g).comp P.eval
  have t (h : H) (v : V.V) : b (V.ρ h v) = b v ≫ a h := by
    change g ≫ P.eval _ = (g ≫ P.eval _) ≫ _
    rw [P.comm,assoc]
  exact (P.universal b t).unique w (fun _ => rfl)

def lift {Y : D} (b : V.V →ₗ[k] (Y ⟶ X)) (hb : ∀ h v, b (V.ρ h v) = b v ≫ a h) :
    Y ⟶ P.obj := (P.universal b hb).choose

@[reassoc] theorem lift_eval {Y : D} (b : V.V →ₗ[k] (Y ⟶ X))
    (hb : ∀ h v, b (V.ρ h v) = b v ≫ a h) (v : V.V) :
    P.lift b hb ≫ P.eval v = b v := (P.universal b hb).choose_spec.1 v

variable {E : Type*} [Category* E] [Abelian E] [Linear k E]
    (G : D ⥤ E) [G.Additive] [G.Linear k] [G.IsRightAdjoint]

def map : Points V ((G.mapLinearMap k).comp a) where
  obj := G.obj P.obj
  eval := (G.mapLinearMap k).comp P.eval
  comm h v := by
    change G.map (P.eval _) = G.map _ ≫ G.map _
    rw [P.comm,G.map_comp]
  universal {Y} b hb := by
    let d := Adjunction.ofIsRightAdjoint G
    let := linear_of_right_adjoint k d
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts G.leftAdjoint
    let := G.leftAdjoint.additive_of_preservesBinaryBiproducts
    let f := (LinearAdjunction.homEquiv k d Y X).toLinearMap.comp b
    have w (h : H) (v : V.V) : f (V.ρ h v) = f v ≫ a h := by
      change (d.homEquiv _ _).symm (b _) = (d.homEquiv _ _).symm (b _) ≫ _
      rw [hb,← d.homEquiv_naturality_right_symm]
      rfl
    refine ⟨d.homEquiv _ _ (P.lift f w),fun v => ?_,fun g r => ?_⟩
    · change _ ≫ G.map (P.eval v) = _
      rw [← d.homEquiv_naturality_right,P.lift_eval]
      exact (d.homEquiv _ _).apply_symm_apply _
    · apply (d.homEquiv _ _).symm.injective
      rw [Equiv.symm_apply_apply]
      apply P.ext
      intro v
      rw [← d.homEquiv_naturality_right_symm,P.lift_eval]
      exact congrArg (d.homEquiv _ _).symm (r v)

end Points
end SchemeAction
end CatLib