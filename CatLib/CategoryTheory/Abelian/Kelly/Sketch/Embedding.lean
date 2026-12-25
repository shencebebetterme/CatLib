/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:41:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Coordinates
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Cokernel


/-! # When the generators embed fully faithfully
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

variable {E' : Type v} [Category.{u} E'] [Preadditive E']

omit [Linear k X] in
theorem reflects (F : X ⥤ E') [F.Full] [F.Faithful] [F.PreservesZeroMorphisms]
    (h : ∀ (i : I) (Z : X) (a : F.obj (r i).B ⟶ F.obj Z), F.map (r i).f ≫ a = 0 →
      ∃! b, F.map (r i).p ≫ b = a) : Respects r (𝟭 X) := by
  intro i Z a ha
  obtain ⟨b,hb,u⟩ := h i Z (F.map a) (by
    rw [← Functor.map_comp,show (r i).f ≫ a = 0 from ha,Functor.map_zero])
  obtain ⟨c,rfl⟩ := F.map_surjective b
  refine ⟨c,F.map_injective (by rw [Functor.map_comp]; exact hb),fun d hd => ?_⟩
  apply F.map_injective
  exact u _ (F.map_comp _ _ |>.symm.trans (congrArg F.map hd))

/-- All representables are local precisely when the marked diagrams
already are cokernels. -/
theorem representable_iff : (∀ A, models k r ((y k X).obj A)) ↔ Respects r (𝟭 X) := by
  constructor
  · intro h
    apply reflects r (y k X)
    exact fun i H => (models_iff k r _).mp (h H) i
  · intro h Z
    exact restricted_local k (𝟭 X) h Z

/-- Under this condition reflection leaves every generator unchanged. -/
def unchanged (h : Respects r (𝟭 X)) :
    free k r ⋙ (models k r).ι ≅ y k X := by
  let e := Functor.whiskerLeft (y k X) (adj k r).unit
  have (Z : X) : IsIso (e.app Z) :=
    inferInstanceAs (IsIso ((adj k r).unit.app ((models k r).ι.obj
      ⟨(y k X).obj Z,(representable_iff k r).mpr h Z⟩)))
  have : IsIso e := NatIso.isIso_of_isIso_app e
  exact (asIso e).symm

theorem gen_iff :
    (gen k r).Full ∧ (gen k r).Faithful ↔ Respects r (𝟭 X) := by
  constructor
  · rintro ⟨_,_⟩
    exact reflects r (gen k r) (fun i Z => gen_respects k r i ((gen k r).obj Z))
  · intro h
    let e : gen k r ⋙ ((generated k r).ι ⋙ (models k r).ι) ≅ y k X := unchanged k r h
    exact ⟨Functor.Full.of_comp_faithful_iso e,Functor.Faithful.of_comp_iso e⟩

end CatLib.Kelly.Sketch
