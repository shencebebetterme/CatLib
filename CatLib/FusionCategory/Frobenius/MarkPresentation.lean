/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:32:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkDual
public import CatLib.FusionCategory.Frobenius.MarkedEstimate

/-! # Integral presentation of all marked targets -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E]
    {q : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}

namespace SourceMark

variable {F : D ⥤ E} [F.Monoidal] {X Y Z W : E}
    (n : SourceNorm q w)

def Central (F : D ⥤ E) [F.Monoidal] : Prop :=
  ∀ {X} (x : SourceMark F X), ∃ c : HalfBraiding X, ∀ {Y} (y : SourceMark F Y),
    Good n (x.tensor y) (y.tensor x) (c.β Y).hom ∧ Good n (y.tensor x) (x.tensor y) (c.β Y).inv

variable (d : DualOver (k := k) F) (c : Coherent n) (h : Cups n d) (b : Central n F)

def moves : WordMoves (tags d).Word where
  good {_ _} f := Lifts n d f
  unit := (tags d).unit_mem
  tensor := (tags d).tensor_mem
  dual := (tags d).dual_mem
  id := id_lifts n d
  comp := comp_lifts n d
  prod := prod_lifts n d
  assoc ha hb hc := by
    induction ha using on_words d with
    | h x =>
      induction hb using on_words d with
      | h y =>
        induction hc using on_words d with
        | h z =>
          exact ⟨(lifts_word n d _ _ _).mpr (c.assoc_hom x y z),
            (lifts_word n d _ _ _).mpr (c.assoc_inv x y z)⟩
  pair ha hb := by
    induction ha using on_words d with
    | h x =>
      induction hb using on_words d with
      | h y =>
        exact ⟨(lifts_word n d _ _ _).mpr (h.pair c x y).1,
          (lifts_word n d _ _ _).mpr (h.pair c x y).2⟩
  cross ha := by
    induction ha using on_words d with
    | h x =>
      obtain ⟨u,hu⟩ := b x
      refine ⟨(tags d).crossing u,?_⟩
      intro B hb
      induction hb using on_words d with
      | h y =>
        exact ⟨(lifts_word n d _ _ _).mpr (hu y).1,
          (lifts_word n d _ _ _).mpr (hu y).2⟩

def presentation :
    IntegralPresentation (k := k) (Word := (tags d).Word)
      ((tags d).lift F) (moves n d c h b) n.r where
  src {_} ha := (source d ha).src
  iso {_} ha := InducedCategory.isoMk (source d ha).iso
  join {_ _} ha hb := eqToIso (congrArg SourceMark.src (source_tensor d ha hb))
  join_hom {_ _} ha hb := by
    induction ha using on_words d with
    | h x =>
      induction hb using on_words d with
      | h y => exact n.id_le _
  join_inv {_ _} ha hb := by
    induction ha using on_words d with
    | h x =>
      induction hb using on_words d with
      | h y => exact n.id_le _
  map_join {_ _} ha hb := by
    induction ha using on_words d with
    | h x =>
      induction hb using on_words d with
      | h y =>
        apply InducedCategory.hom_ext
        change F.map (𝟙 (x.src ⊗ y.src)) = (x.tensor y).iso.hom ≫
          (x.iso.inv ⊗ₘ y.iso.inv) ≫ μ F x.src y.src
        simp [tensor]
  lift {_ _} ha hb f hf := by
    obtain ⟨_,_,hf⟩ := hf
    obtain ⟨g,hg,e⟩ := (good_iff n _ _ _).mp hf
    exact ⟨g,hg,InducedCategory.hom_ext e⟩

theorem covers : IntegralPresentation.Covers n (presentation n d c h b) :=
  fun A => ⟨image d A,(tags d).word_mem _,rfl⟩


theorem liftable {A B : (tags d).Obj} (f : A ⟶ B) :
    IntegralPresentation.Liftable n (presentation n d c h b) f ↔ Lifts n d f := by
  constructor
  · rintro ⟨ha,hb,g,hg,e⟩
    exact ⟨ha,hb,(good_iff n _ _ _).mpr ⟨g,hg,congrArg (tags d).eval.map e⟩⟩
  · intro hf
    obtain ⟨ha,hb,_⟩ := id hf
    exact IntegralPresentation.of_good n (presentation n d c h b) ha hb hf

def Pivotal (r : PivotalStructure E) : Prop :=
  ∀ {X} (x : SourceMark F X), Good n (x.tensor (d x)) (one F) (pivotalCap r X)

theorem caps (r : PivotalStructure E) (hr : Pivotal n d r) :
    IntegralPresentation.Caps n (presentation n d c h b) ((tags d).pivot r) where
  cup ha := by
    induction ha using on_words d with
    | h x => exact (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (h.cup x))
  eval ha := by
    induction ha using on_words d with
    | h x => exact (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (h.eval x))
  leftInv ha := by
    induction ha using on_words d with
    | h x => exact (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (c.left_inv x))
  right ha := by
    induction ha using on_words d with
    | h x => exact (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (c.right_hom x))
  rightInv ha := by
    induction ha using on_words d with
    | h x => exact (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (c.right_inv x))
  cap ha := by
    induction ha using on_words d with
    | h x => exact (liftable n d c h b _).mpr ((lifts_word n d _ _ _).mpr (hr x))

end SourceMark
end CatLib.Frobenius
