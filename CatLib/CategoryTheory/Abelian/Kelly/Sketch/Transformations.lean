/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:35:49 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Test


/-! # Extending natural transformations along the generators

For each object, transpose the map between restricted Hom presheaves
induced by the transformation on the generators.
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
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {I : Type u} {r : I → Relation X} (F : Completion k r ⥤ E) [F.Additive]
  [F.Linear k] [PreservesFiniteColimits F]
  (G : Completion k r ⥤ E) [G.Additive] [G.Linear k] [PreservesFiniteColimits G]
  (α : gen k r ⋙ F ⟶ gen k r ⋙ G)

def changeTest (Z : E) : (test G).obj Z ⟶ (test F).obj Z :=
  ObjectProperty.homMk (ObjectProperty.homMk {
    app B := ModuleCat.homEquiv.symm {
      toFun f := α.app B.unop ≫ f
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
      map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _ }
    naturality B C f := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      change α.app C.unop ≫ (gen k r ⋙ G).map f.unop ≫ x =
        (gen k r ⋙ F).map f.unop ≫ α.app B.unop ≫ x
      rw [NatTrans.naturality_assoc] })

theorem changeTest_app (B : X) {Z : E} (a : (free k r).obj B ⟶ (test G).obj Z) :
    testEquiv F B Z (a ≫ changeTest F G α Z) = α.app B ≫ testEquiv G B Z a :=
  point_right k r _ _

def extendAt (A : Completion k r) : F.obj A ⟶ G.obj A :=
  ((test_universal F).equiv A (G.obj A)).symm
    (testMap G A (𝟙 _) ≫ changeTest F G α _)

theorem extendAt_app {A : Completion k r} (B : X) (b : (gen k r).obj B ⟶ A) :
    F.map b ≫ extendAt F G α A = α.app B ≫ G.map b := by
  have e : testMap F A (extendAt F G α A) =
      testMap G A (𝟙 _) ≫ changeTest F G α _ :=
    ((test_universal F).equiv A (G.obj A)).apply_symm_apply _
  rw [← testMap_app F _ B b,e,← assoc,changeTest_app,testMap_app,comp_id]

def extendNat : F ⟶ G where
  app := extendAt F G α
  naturality A B f := by
    apply test_ext F
    intro C c
    rw [← assoc,← F.map_comp,extendAt_app,G.map_comp,← assoc (F.map c),extendAt_app,assoc]

/-- Restriction is fully faithful on right exact linear functors. -/
theorem existsUnique_natTrans : ∃! β : F ⟶ G, Functor.whiskerLeft (gen k r) β = α := by
  refine ⟨extendNat F G α,?_,fun β h => ?_⟩
  · refine NatTrans.ext (funext fun B => ?_)
    have e := extendAt_app F G α B (𝟙 ((gen k r).obj B))
    rw [F.map_id,G.map_id,id_comp] at e
    exact e.trans (comp_id (α.app B))
  · refine NatTrans.ext (funext fun A => test_ext F fun B b => ?_)
    rw [β.naturality,← h]
    exact (extendAt_app F G (Functor.whiskerLeft (gen k r) β) B b).symm

end CatLib.Kelly.Sketch
