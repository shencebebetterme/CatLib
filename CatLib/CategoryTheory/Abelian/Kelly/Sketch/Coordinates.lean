/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:31:02 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Closure
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Nerve


/-! # Coordinates on the finite colimit closure

Maps out of the generators detect morphisms into any local presheaf.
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

variable {I : Type u} (r : I → Relation X)

variable (B : X) (A : Completion k r)

/-- The Yoneda bijection for generators in the finite closure. -/
def coordinate : ((gen k r).obj B ⟶ A) ≃ₗ[k] A.obj.obj.obj.obj (op B) where
  toFun a := point k r B A.obj a.hom
  invFun x := ObjectProperty.homMk ((point k r B A.obj).symm x)
  left_inv _ := ObjectProperty.hom_ext _ (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := LinearEquiv.apply_symm_apply _ _
  map_add' a b := map_add (point k r B A.obj) a.hom b.hom
  map_smul' a f := map_smul (point k r B A.obj) a f.hom

theorem coordinate_left {C : X} (f : B ⟶ C) (a : (gen k r).obj C ⟶ A) :
    coordinate k r B A ((gen k r).map f ≫ a) =
      A.obj.obj.obj.map f.op (coordinate k r C A a) :=
  point_left k r f _ _

theorem coordinate_symm_left {C : X} (f : B ⟶ C) (x : A.obj.obj.obj.obj (op C)) :
    (coordinate k r B A).symm (A.obj.obj.obj.map f.op x) =
      (gen k r).map f ≫ (coordinate k r C A).symm x := by
  apply (coordinate k r B A).injective
  rw [coordinate_left,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem on_generators {H : Models k r} {u v : A.obj ⟶ H}
    (h : ∀ (B : X) (b : (gen k r).obj B ⟶ A), b.hom ≫ u = b.hom ≫ v) :
    u = v := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun B => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨b,rfl⟩ := (coordinate k r B.unop A).surjective x
  exact (point_right k r u b.hom).symm.trans
    ((congrArg (point k r B.unop H) (h _ b)).trans (point_right k r v b.hom))

end CatLib.Kelly.Sketch
