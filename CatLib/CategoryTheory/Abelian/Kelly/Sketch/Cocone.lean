/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:47:46 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Doubles


/-! # From an ordinary cocone to a transformation of linear presheaves
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {k : Type u} [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {P : Type w} [Category.{u} P] [Preadditive P] [Linear k P]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {I : Type u} {r : I → Relation X}
  {F : X ⥤ P} {G : X ⥤ E} {M : P} {Z : E} {H K : Models k r}

/-- Coordinates for maps from the generators to a fixed target. -/
structure Values (F : X ⥤ P) (M : P) (H : Models k r) where
  atObj : ∀ A, (F.obj A ⟶ M) ≃ₗ[k] H.obj.obj.obj (op A)
  nat : ∀ {A B} (f : A ⟶ B) (b : F.obj B ⟶ M),
    atObj A (F.map f ≫ b) = H.obj.obj.map f.op (atObj B b)

theorem Values.left (p : Values F M H) {A B} (f : A ⟶ B) (x : H.obj.obj.obj (op B)) :
    (p.atObj A).symm (H.obj.obj.map f.op x) = F.map f ≫ (p.atObj B).symm x := by
  apply (p.atObj A).injective
  rw [LinearEquiv.apply_symm_apply,p.nat,LinearEquiv.apply_symm_apply]

variable [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  (s : Cocone (CostructuredArrow.proj F M ⋙ G))
  (h : Doubles X) (p : Values F M H) (q : Values G s.pt K)

def coconeMap : H ⟶ K :=
  ObjectProperty.homMk (ObjectProperty.homMk {
    app B := ModuleCat.homEquiv.symm ((q.atObj B.unop).toLinearMap.comp
      ((linearLeg k s h B.unop).comp (p.atObj B.unop).symm.toLinearMap))
    naturality B C f := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      change q.atObj C.unop (leg s _
        ((p.atObj C.unop).symm (H.obj.obj.map f.unop.op x))) =
        K.obj.obj.map f.unop.op (q.atObj B.unop (leg s _ ((p.atObj B.unop).symm x)))
      rw [p.left,leg_nat,q.nat] })

theorem coconeMap_app {A : X} (a : F.obj A ⟶ M) :
    (coconeMap s h p q).hom.hom.app (op A) (p.atObj A a) = q.atObj A (leg s A a) := by
  change q.atObj A (leg s A ((p.atObj A).symm (p.atObj A a))) = _
  rw [LinearEquiv.symm_apply_apply]

def freeValues (H : Models k r) : Values (free k r) H H where
  atObj A := point k r A H
  nat f b := point_left k r f _ b

def realization {M : Models k r}
    (s : Cocone (CostructuredArrow.proj (free k r) M ⋙ free k r)) (h : Doubles X) : M ⟶ s.pt :=
  coconeMap s h (freeValues M) (freeValues s.pt)

theorem realization_apply {M : Models k r}
    (s : Cocone (CostructuredArrow.proj (free k r) M ⋙ free k r)) (h : Doubles X)
    {A : X} (a : (free k r).obj A ⟶ M) : a ≫ realization s h = leg s A a := by
  apply (point k r A _).injective
  rw [point_right]
  exact coconeMap_app s h (freeValues M) (freeValues s.pt) a

/-- Ordinary density of the reflected Yoneda embedding. -/
theorem free_dense (k : Type u) [CommRing k] [Linear k X] (r : I → Relation X) (h : Doubles X) :
    (free k r).IsDense where
  isDenseAt M := by
    refine ⟨{ desc s := realization s h, fac := ?_, uniq := ?_ }⟩
    · intro s j
      change (𝟙 _ ≫ j.hom) ≫ _ = _
      rw [id_comp]
      exact realization_apply s h j.hom
    · intro s m hm
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      refine NatTrans.ext (funext fun B => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
      obtain ⟨b,rfl⟩ := (point k r B.unop M).surjective x
      have e : (𝟙 _ ≫ b) ≫ m = leg s _ b := hm (CostructuredArrow.mk b)
      rw [id_comp] at e
      exact (point_right k r m b).symm.trans ((congrArg (point k r _ _) (e.trans
        (realization_apply s h b).symm)).trans (point_right k r (realization s h) b))

end CatLib.Kelly.Sketch
