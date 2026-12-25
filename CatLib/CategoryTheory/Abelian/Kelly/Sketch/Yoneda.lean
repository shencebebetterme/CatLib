/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:22:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Presheaves


/-! # Evaluation on linear presheaves is represented by a finitely presentable object
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {k} (A : X) (H : Psh k X)

/-- A section at A gives a linear natural transformation. -/
def pullSection (x : H.obj.obj (op A)) : (y k X).obj A ⟶ H :=
  ObjectProperty.homMk {
    app B := ModuleCat.homEquiv.symm {
      toFun f := H.obj.map f.op x
      map_add' f g := by
        change H.obj.map (f.op + g.op) x = _
        rw [H.obj.map_add]
        rfl
      map_smul' a f := by
        change H.obj.map (a • f.op) x = _
        rw [H.obj.map_smul]
        rfl }
    naturality B C g := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun f => ?_
      change H.obj.map (f.op ≫ g) x = _
      rw [H.obj.map_comp]
      rfl }

theorem app_eq (α : (y k X).obj A ⟶ H) (B : X) (g : B ⟶ A) :
    α.hom.app (op B) g = H.obj.map g.op (α.hom.app (op A) (𝟙 A)) := by
  have h := congrArg (fun t => ModuleCat.Hom.hom t (𝟙 A)) (α.hom.naturality g.op)
  change α.hom.app (op B) (g ≫ 𝟙 A) = _ at h
  rwa [comp_id] at h

def evaluate : ((y k X).obj A ⟶ H) ≃ₗ[k] H.obj.obj (op A) where
  toFun α := α.hom.app (op A) (𝟙 A)
  invFun := pullSection A H
  left_inv α := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B =>
    ModuleCat.hom_ext (LinearMap.ext fun g => (app_eq A H α B.unop g).symm)))
  right_inv x := by
    change H.obj.map (𝟙 (op A)) x = x
    rw [H.obj.map_id]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluate_left {B : X} (f : B ⟶ A) (α : (y k X).obj A ⟶ H) :
    evaluate B H ((y k X).map f ≫ α) = H.obj.map f.op (evaluate A H α) := by
  change α.hom.app (op B) (𝟙 B ≫ f) = _
  rw [id_comp]
  exact app_eq _ _ _ _ _

theorem evaluate_right {G : Psh k X} (g : H ⟶ G) (α : (y k X).obj A ⟶ H) :
    evaluate A G (α ≫ g) = g.hom.app (op A) (evaluate A H α) := rfl

variable (k)

def evaluateIso : coyoneda.obj (op ((y k X).obj A)) ≅
    (additiveLinear k X).ι ⋙ (evaluation _ _).obj (op A) ⋙ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents (fun H => (evaluate A H).toEquiv.toIso) (by intros; rfl)

/-- Evaluation preserves filtered colimits, including after forgetting
the k-module structure. -/
instance : IsFinitelyPresentable.{u} ((y k X).obj A) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso (evaluateIso k A).symm

end CatLib.Kelly.Sketch
