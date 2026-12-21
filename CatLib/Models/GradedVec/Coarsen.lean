/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:04:38 +08:00
-/
module

public import CatLib.Models.GradedVec.Categories
public import CatLib.TensorCategory.Grading.Clifford.UnitFactor

/-! # Grading monoid-graded vector spaces by a group -/
@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory Category Limits MonoidalCategory
open scoped Classical ZeroObject
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable (k : Type u) [Field k] {A : Type u} [Monoid A] {G : Type*} [Group G] (p : A →* G)

def cut (g : G) : 𝟭 (GradedVec k A) ⟶ 𝟭 (GradedVec k A) where
  app X := (IsFinite k A).homMk {
    app i := if p i.as = g then 𝟙 _ else 0
    naturality := by
      rintro ⟨a⟩ ⟨b⟩ f
      obtain rfl := Discrete.eq_of_hom f
      split <;> simp }
  naturality := by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨a⟩
    change f.hom.app ⟨a⟩ ≫ (if p a = g then 𝟙 _ else 0) =
      (if p a = g then 𝟙 _ else 0) ≫ f.hom.app ⟨a⟩
    split <;> simp

theorem cut_eval (g : G) (X : GradedVec k A) (a : A) :
    (eval k a).map ((cut k p g).app X) =
      if p a = g then 𝟙 ((eval k a).obj X) else 0 := rfl

theorem cut_iff (g : G) (X : GradedVec k A) :
    (cut k p g).app X = 𝟙 X ↔ ∀ a ∈ support k A X.obj, p a = g := by
  constructor
  · intro h a ha
    by_contra ne
    have e := cut_eval k p g X a
    erw [h,ite_eq_right ne,(eval k a).map_id] at e
    exact not_nontrivial_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp
      ((IsZero.iff_id_eq_zero _).mpr e)) ha
  · intro h
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨a⟩
    change (eval k a).map ((cut k p g).app X) = 𝟙 _
    rw [cut_eval]
    split
    · rfl
    · exact (isZero_of_notMem_support X.obj (fun t => ‹p a ≠ g› (h a t))).eq_of_src _ _

theorem line_cut (a : A) : (cut k p (p a)).app (line k a) = 𝟙 _ := by
  apply (cut_iff ..).mpr
  intro b hb
  by_cases h : a = b
  · rw [h]
  exact (not_nontrivial_iff_subsingleton.mpr (line_off k h) hb).elim

def coarsen : TensorGrading G (GradedVec k A) where
  π := cut k p
  idem g X := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨a⟩
    change (eval k a).map ((cut k p g).app X ≫ (cut k p g).app X) = (eval k a).map ((cut k p g).app X)
    rw [(eval k a).map_comp,cut_eval]
    split <;> simp
  orthogonal {g h} ne X := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨a⟩
    change (eval k a).map ((cut k p g).app X ≫ (cut k p h).app X) = 0
    rw [(eval k a).map_comp,cut_eval,cut_eval]
    split_ifs with b c
    · exact (ne (b.symm.trans c)).elim
    all_goals simp
  total X := by
    let s := (X.property.1.image p).toFinset
    refine ⟨s,?_⟩
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨a⟩
    change (eval k a).map (∑ g ∈ s, (cut k p g).app X) = 𝟙 _
    by_cases h : a ∈ support k A X.obj
    · have t : p a ∈ s := (X.property.1.image p).mem_toFinset.mpr ⟨a,h,rfl⟩
      rw [(eval k a).map_sum]
      simp only [cut_eval,Finset.sum_ite_eq,t,↓reduceIte]
      rfl
    · exact (isZero_of_notMem_support X.obj h).eq_of_src _ _
  one := by
    let e := lineUnitIso k A
    apply (cancel_epi e.hom).mp
    erw [(cut k p 1).naturality e.hom,show (cut k p 1).app (line k 1) = 𝟙 _ from
      by simpa using line_cut k p 1,id_comp]
  tensor {g h X Y} x y := by
    apply (cut_iff ..).mpr
    intro a ha
    obtain ⟨u,r,v,t,rfl⟩ := support_tensor_subset X.obj Y.obj ha
    rw [map_mul,(cut_iff ..).mp x u r,(cut_iff ..).mp y v t]

end CatLib.GradedVec
