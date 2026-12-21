/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:20:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.HopfQuotient

/-! # Retracts of functors preserve colimits -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]

theorem preserves_retract {D J : Type*} [Category* D] [Category* J]
    {F G : C ⥤ D} (i : F ⟶ G) (p : G ⟶ F) (h : ∀ X, i.app X ≫ p.app X = 𝟙 _)
    (K : J ⥤ C) [PreservesColimit K G] : PreservesColimit K F where
  preserves {c} t := by
    let L := isColimitOfPreserves G t
    let d (s : Cocone (K ⋙ F)) := L.desc ((Cocone.precompose (Functor.whiskerLeft K p)).obj s)
    have e (s : Cocone (K ⋙ F)) (j : J) :
        G.map (c.ι.app j) ≫ d s = p.app (K.obj j) ≫ s.ι.app j := L.fac _ j
    refine ⟨{ desc := fun s => i.app c.pt ≫ d s
              fac := ?_
              uniq := ?_ }⟩
    · intro s j
      change F.map (c.ι.app j) ≫ i.app c.pt ≫ d s = _
      erw [i.naturality_assoc,e,← assoc,h,id_comp]
    · intro s m hm
      have w : p.app c.pt ≫ m = d s := by
        apply L.hom_ext
        intro j
        change G.map (c.ι.app j) ≫ p.app c.pt ≫ m = G.map (c.ι.app j) ≫ d s
        erw [p.naturality_assoc,e]
        exact congrArg (_ ≫ ·) (hm j)
      erw [← w,← assoc,h,id_comp]

variable {T P : Monad C} {f : T ⟶ P} {g : P ⟶ T} (h : f ≫ g = 𝟙 T)
include h

theorem retract_app (X : C) : f.app X ≫ g.app X = 𝟙 _ :=
  NatTrans.congr_app (congrArg MonadHom.toNatTrans h) X

theorem retract_preserves (p : PreservesReflexive P.toFunctor) : PreservesReflexive T.toFunctor := by
  intro X Y u v _
  have := p u v
  exact preserves_retract f.toNatTrans g.toNatTrans (retract_app h) _

end CatLib.Bimonad.Cross
