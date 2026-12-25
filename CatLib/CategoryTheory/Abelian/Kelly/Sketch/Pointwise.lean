/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:48:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Cocone
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Test
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Recover


/-! # Computing the extension pointwise on the category of generators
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

def sourceValues (M : Completion k r) : Values (gen k r) M M.obj where
  atObj A := coordinate k r A M
  nat f b := coordinate_left k r _ _ f b

def targetValues (Z : E) : Values (gen k r ⋙ F) Z ((test F).obj Z) where
  atObj _ := LinearEquiv.refl k _
  nat _ _ := rfl

variable {M : Completion k r} (h : Doubles X)
  (s : Cocone (CostructuredArrow.proj (gen k r) M ⋙ gen k r ⋙ F))

def descend : F.obj M ⟶ s.pt :=
  ((test_universal F).equiv M s.pt).symm (coconeMap s h (sourceValues M) (targetValues F s.pt))

theorem descend_fac {B : X} (b : (gen k r).obj B ⟶ M) :
    F.map b ≫ descend F h s = leg s B b := by
  have e : testMap F M (descend F h s) = coconeMap s h (sourceValues M) (targetValues F s.pt) :=
    ((test_universal F).equiv M s.pt).apply_symm_apply _
  rw [← testMap_app F _ B b,e]
  exact (point_right k r _ b.hom).trans
    (coconeMap_app s h (sourceValues M) (targetValues F s.pt) b)

variable {H : X ⥤ E} (e : gen k r ⋙ F ≅ H)

def convertCocone (c : Cocone (CostructuredArrow.proj (gen k r) M ⋙ H)) :
    Cocone (CostructuredArrow.proj (gen k r) M ⋙ gen k r ⋙ F) where
  pt := c.pt
  ι := Functor.whiskerLeft _ e.hom ≫ c.ι

/-- Every right exact functor realizes the pointwise left Kan extension
of its restriction. -/
def pointwise :
    (Functor.LeftExtension.mk F e.inv).IsPointwiseLeftKanExtension := by
  intro A
  refine { desc c := descend F h (convertCocone F e c), fac := ?_, uniq := ?_ }
  · intro c j
    change (e.inv.app j.left ≫ F.map j.hom) ≫ _ = _
    rw [assoc,descend_fac]
    exact e.inv_hom_id_app_assoc j.left (c.ι.app j)
  · intro c m hm
    apply test_ext F
    intro B b
    rw [descend_fac]
    have d : (e.inv.app B ≫ F.map b) ≫ m = _ := hm (CostructuredArrow.mk b)
    rw [assoc] at d
    exact (cancel_epi (e.inv.app B)).mp (d.trans (e.inv_hom_id_app_assoc B _).symm)

/-- Ordinary density also holds in the finite colimit closure. -/
theorem gen_dense (h : Doubles X) : (gen k r).IsDense :=
  (Functor.isDense_iff_nonempty_isPointwiseLeftKanExtension _).mpr
    ⟨pointwise (𝟭 (Completion k r)) h (gen k r).rightUnitor⟩

end CatLib.Kelly.Sketch
