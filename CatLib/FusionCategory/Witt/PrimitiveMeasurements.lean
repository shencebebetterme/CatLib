/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:08:53 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimitiveForms
public import Mathlib.Data.List.Forall2

/-! # Measuring primitive twists on factors of Deligne products

The relation below attaches a scalar to an actual model using a
numbering of the given rule and a ribbon structure. For a primitive
rule it determines the class without any preferred choice of either.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory FusionTable FusionCenter PropertySProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 870000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} {t : FusionTable n} {i : Fin n} {X Y : Model k} {z w : k}

/-- A measurement at a given position of the fusion rule. -/
def HasTwist (t : FusionTable n) (i : Fin n) (X : Model k) (z : k) : Prop :=
  ∃ e : Fin n ≃ SimpleClass X.C, categoryTable k e = t ∧
    ∃ r : RibbonStructure X.C, twistScalar k r (e i) = z

omit [IsAlgClosed k] [CharZero k] in
theorem HasTwist.realizes (h : HasTwist t i X z) : RealizesRule t X :=
  relabels_iff_exists_categoryTable.mpr ⟨h.choose,h.choose_spec.1⟩

omit [CharZero k] in
theorem HasTwist.reverse (h : HasTwist t i X z) : HasTwist t i X.reverse z⁻¹ := by
  obtain ⟨e,u,r,rfl⟩ := h
  exact ⟨e,u,r.reverse,reverseRibbon_twist_over k r _⟩

namespace PrimitiveRule
variable {F : PrimitiveFamily m} {d : ℕ} (a : PrimitiveRule F t i d)
include a

theorem hasTwist_model (z : {q : k // IsPrimitiveRoot q m}) :
    HasTwist t i (a.model k z) z.val := by
  obtain ⟨e,p⟩ := ((a.classificationByTwist k).realizes z).exists_categoryTable
  obtain ⟨r⟩ := a.unique_ribbon k e p
  exact ⟨e,p,r.default,a.model_twist k z e p r.default⟩

theorem existsUnique_twist (h : RealizesRule t X) : ∃! z, HasTwist t i X z := by
  obtain ⟨e,p⟩ := h.exists_categoryTable
  obtain ⟨r⟩ := a.unique_ribbon k e p
  refine ⟨_,⟨e,p,r.default,rfl⟩,?_⟩
  rintro z ⟨f,q,s,rfl⟩
  exact (a.class_eq_iff k (X:=X) (Y:=X) f q s e p r.default).mp rfl

theorem hasTwist_iff :
    HasTwist t i X z ↔ RealizesRule t X ∧
      ∃ h : IsPrimitiveRoot z m, classOf X = classOf (a.model k ⟨z,h⟩) := by
  constructor
  · rintro ⟨e,p,r,rfl⟩
    obtain ⟨q,h,u⟩ := a.measure_over k (X:=X) e p r
    rw [u]
    exact ⟨relabels_iff_exists_categoryTable.mpr ⟨e,p⟩,q.property,h⟩
  rintro ⟨p,h,v⟩
  obtain ⟨e,b⟩ := p.exists_categoryTable
  obtain ⟨r⟩ := a.unique_ribbon k e b
  obtain ⟨f,q,s,u⟩ := a.hasTwist_model (k:=k) ⟨z,h⟩
  exact ⟨e,b,r.default,((a.class_eq_iff k e b r.default f q s).mp v).trans u⟩

theorem same_twist (p : HasTwist t i X z) (q : HasTwist t i Y w) :
    classOf X = classOf Y ↔ z = w := by
  obtain ⟨e,h,r,rfl⟩ := p
  obtain ⟨f,g,s,rfl⟩ := q
  exact a.class_eq_iff k e h r f g s

theorem inverse_twist (p : HasTwist t i X z) (q : HasTwist t i Y w) :
    classOf X = -classOf Y ↔ z = w⁻¹ := by
  rw [← reverse_class]
  exact a.same_twist p q.reverse

variable {L : List (Model k)} {v : List k}

/-- All realizations can be measured, and the list of measured scalars is unique. -/
theorem existsUnique_measurements (h : ∀ X ∈ L, RealizesRule t X) :
    ∃! v, List.Forall₂ (HasTwist t i) L v := by
  induction L with
  | nil =>
    exact ⟨[],.nil,fun _ b => List.forall₂_nil_left_iff.mp b⟩
  | cons X L ih =>
    obtain ⟨z,e,u⟩ := a.existsUnique_twist (h X List.mem_cons_self)
    obtain ⟨w,f,q⟩ := ih (fun Y b => h Y (List.mem_cons_of_mem _ b))
    refine ⟨z :: w,.cons e f,?_⟩
    intro l j
    cases j with
    | cons g s => rw [u _ g,q _ s]

theorem measured_letters (h : List.Forall₂ (HasTwist t i) L v) : Letters L ∧ Oriented L := by
  induction h with
  | nil => exact ⟨by simp [Letters],by simp [Oriented]⟩
  | @cons X z L v p _ ih =>
    have u : classOf X ≠ -classOf X := by
      intro e
      apply addOrderOf_eq_zero_iff.mp (a.order k p.realizes)
      exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.mp e.symm⟩
    exact ⟨List.forall_mem_cons.mpr ⟨a.property_over k p.realizes,ih.1⟩,
      List.forall_mem_cons.mpr ⟨u,ih.2⟩⟩

theorem anisotropic_iff (h : List.Forall₂ (HasTwist t i) L v) :
    IsCompletelyAnisotropic k (Model.tensorList L).C ↔ v.Pairwise (fun z w => z ≠ w⁻¹) := by
  rw [PropertySProduct.anisotropic_iff (a.measured_letters h).1,Reduced]
  induction h with
  | nil => simp
  | cons p h ih =>
    rw [List.pairwise_cons,List.pairwise_cons,ih]
    refine and_congr ?_ Iff.rfl
    clear ih
    induction h with
    | nil => simp
    | cons q h t =>
      rw [List.forall_mem_cons,List.forall_mem_cons]
      exact and_congr (not_congr (a.inverse_twist p q)) t

end PrimitiveRule
end CatLib.Witt
