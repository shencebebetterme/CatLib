/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:55:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Lift
public import Mathlib.CategoryTheory.Monad.Limits

/-! # Reflexive coequalizers in the fibers of an exact polyad -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
variable [T.Exact]
attribute [local instance] Exact.preserves

theorem reflexive_map {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {X Y : A} (f g : X ⟶ Y) [IsReflexivePair f g] : IsReflexivePair (F.map f) (F.map g) := by
  obtain ⟨s,sf,sg⟩ := IsReflexivePair.common_section f g
  exact IsReflexivePair.mk' (F.map s) (by rw [← F.map_comp,sf,F.map_id])
    (by rw [← F.map_comp,sg,F.map_id])

variable {X Y Z : T.Fiber i} (f g : X ⟶ Y)

section
variable [IsReflexivePair f g]

instance underlying_pair : IsReflexivePair f.f g.f := reflexive_map (T.diag i).forget f g

instance create : CreatesColimit (parallelPair f g) (T.diag i).forget := by
  let U := (T.diag i).forget
  let I := (T.diag i).toFunctor
  let : PreservesColimit (parallelPair f g ⋙ U) I := by
    refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ I
      (diagramIsoParallelPair (parallelPair f g ⋙ U)).symm ?_
    exact inferInstanceAs (PreservesColimit (parallelPair f.f g.f) (T.F (𝟙 i)))
  let : PreservesColimit ((parallelPair f g ⋙ U) ⋙ I) I := by
    refine @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ I
      (diagramIsoParallelPair ((parallelPair f g ⋙ U) ⋙ I)).symm ?_
    let : IsReflexivePair ((T.F (𝟙 i)).map f.f) ((T.F (𝟙 i)).map g.f) := reflexive_map _ _ _
    exact inferInstanceAs (PreservesColimit
      (parallelPair ((T.F (𝟙 i)).map f.f) ((T.F (𝟙 i)).map g.f)) (T.F (𝟙 i)))
  exact Monad.forgetCreatesColimit _

instance mapped_colimit : HasColimit (parallelPair f g ⋙ (T.diag i).forget) := by
  let := Exact.has (T := T) i
  refine @hasColimit_of_iso _ _ _ _ _ _ ?_ (diagramIsoParallelPair (parallelPair f g ⋙ (T.diag i).forget))
  exact inferInstanceAs (HasCoequalizer f.f g.f)

instance hasFiber (i : D) : HasReflexiveCoequalizers (T.Fiber i) where
  has_coeq _ _ _ _ _ := hasColimit_of_created _ (T.diag i).forget

instance preserves_forget (i : D) : Monad.PreservesColimitOfIsReflexivePair (T.diag i).forget where
  out _ _ f g _ := by infer_instance

end

theorem underlying {p : Y ⟶ Z} (q : ReflexiveQuotient f g p) :
    ReflexiveQuotient f.f g.f p.f := q.map (T.diag i).forget

theorem preserve_from_underlying {A : Type*} [Category.{r} A] [HasReflexiveCoequalizers A]
    (F : A ⥤ T.Fiber i)
    (h : ∀ {X Y Z : A} (f g : X ⟶ Y) (p : Y ⟶ Z), ReflexiveQuotient f g p →
      ReflexiveQuotient (F.map f).f (F.map g).f (F.map p).f) :
    Monad.PreservesColimitOfIsReflexivePair F where
  out {X Y} f g _ := by
    have q := ReflexiveQuotient.chosen f g
    let := reflexive_map F f g
    apply preservesColimit_of_preserves_colimit_cocone q.colimit.some
    refine (isColimitMapCoconeCoforkEquiv F q.condition).symm ?_
    apply isColimitOfIsColimitCoforkMap (T.diag i).forget
    exact (h f g _ q).colimit.some

end CatLib.Polyad
