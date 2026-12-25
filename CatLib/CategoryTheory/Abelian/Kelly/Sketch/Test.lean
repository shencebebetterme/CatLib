/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:31:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Coordinates
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Gluing
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Cokernel


/-! # The canonical pairing associated to any right exact linear functor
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

/-- Restrict F to the generators and form its nerve. -/
abbrev test := nerve k (gen k r ⋙ F) ((gen_respects k r).comp F)

def testMap (A : Completion k r) {Z : E} (g : F.obj A ⟶ Z) :
    A.obj ⟶ (test F).obj Z :=
  ObjectProperty.homMk (ObjectProperty.homMk {
    app B := ModuleCat.homEquiv.symm {
      toFun x := F.map ((coordinate k r B.unop A).symm x) ≫ g
      map_add' x y := by
        rw [map_add,F.map_add,Preadditive.add_comp]
      map_smul' a x := by
        rw [map_smul,F.map_smul,Linear.smul_comp]
        rfl }
    naturality B C f := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      change F.map ((coordinate k r C.unop A).symm (A.obj.obj.obj.map f.unop.op x)) ≫ g =
        F.map ((gen k r).map f.unop) ≫ F.map ((coordinate k r B.unop A).symm x) ≫ g
      rw [coordinate_symm_left k r C.unop A f.unop,F.map_comp,assoc] })

abbrev testEquiv (B : X) (Z : E) :
    ((free k r).obj B ⟶ (test F).obj Z) ≃ₗ[k] (F.obj ((gen k r).obj B) ⟶ Z) :=
  freeEquiv k _ ((gen_respects k r).comp F) B Z

theorem testMap_app {A : Completion k r} {Z : E} (g : F.obj A ⟶ Z)
    (B : X) (b : (gen k r).obj B ⟶ A) :
    testEquiv F B Z (b.hom ≫ testMap F A g) = F.map b ≫ g := by
  refine (point_right k r (testMap F A g) b.hom).trans ?_
  change F.map ((coordinate k r B A).symm (coordinate k r B A b)) ≫ g = _
  rw [LinearEquiv.symm_apply_apply]

def testPairing : Pairing (generated k r).ι (test F) F where
  app A _ := testMap F A
  left {A B Z} f g := by
    apply on_generators k r A
    intro C c
    apply (testEquiv F C Z).injective
    rw [testMap_app,← assoc]
    refine Eq.trans ?_ (testMap_app F g C (c ≫ f)).symm
    rw [F.map_comp,assoc]
  right {A Z W} g f := by
    apply on_generators k r A
    intro B b
    apply (testEquiv F B W).injective
    rw [testMap_app,← assoc]
    refine Eq.trans ?_ (freeEquiv_right k _ ((gen_respects k r).comp F)
      (b.hom ≫ testMap F A g) f).symm
    change _ = testEquiv F B Z (b.hom ≫ testMap F A g) ≫ f
    rw [testMap_app,assoc]

theorem test_on_free (B : X) (Z : E) (g : F.obj ((gen k r).obj B) ⟶ Z) :
    testEquiv F B Z (testMap F _ g) = g := by
  have e := testMap_app F g B (𝟙 _)
  change testEquiv F B Z (𝟙 _ ≫ _) = _ at e
  rw [id_comp,F.map_id,id_comp] at e
  exact e

/-- The values of every right exact linear functor represent the corresponding
restricted Hom functors. -/
theorem test_universal : (testPairing F).Universal := by
  intro A Z
  refine generated_induction k r (fun B => Function.Bijective ((testPairing F).app B Z))
    ?_ (fun e h => (testPairing F).iso Z e h) ?_ A
  · intro B
    constructor
    · intro a b hab
      exact (test_on_free F B Z a).symm.trans
        ((congrArg (testEquiv F B Z) hab).trans (test_on_free F B Z b))
    · intro g
      exact ⟨testEquiv F B Z g,
        (testEquiv F B Z).injective (test_on_free F B Z _)⟩
  · intro J _ _ D c hc ih
    exact (testPairing F).colimit Z (isColimitOfPreserves _ hc) (isColimitOfPreserves _ hc) ih

theorem test_ext {A : Completion k r} {Z : E} {f g : F.obj A ⟶ Z}
    (h : ∀ (B : X) (b : (gen k r).obj B ⟶ A), F.map b ≫ f = F.map b ≫ g) : f = g := by
  apply (test_universal F A Z).1
  apply on_generators k r A
  intro B b
  apply (testEquiv F B Z).injective
  exact (testMap_app F f B b).trans ((h B b).trans (testMap_app F g B b).symm)

end CatLib.Kelly.Sketch
