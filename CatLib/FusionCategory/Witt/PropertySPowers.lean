/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:27:57 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertySFactors

/-! # Categorical cancellation and orders of classes with property S

An opposite pair can be deleted from a product without changing its Witt
class. The dimension strictly decreases. Together with the shared-image
test this makes the no-pair criterion necessary and sufficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Model k} {L M T : List (Model k)}

namespace PropertySProduct

omit [CharZero k] in
theorem Letters.append (l : Letters L) (m : Letters M) : Letters (L ++ M) :=
  fun X h => (List.mem_append.mp h).elim (l X) (m X)

theorem Letters.reverse (l : Letters L) : Letters (L.map Model.reverse) := by
  intro X h
  obtain ⟨Y,m,rfl⟩ := List.mem_map.mp h
  exact (l Y m).reverse

omit [CharZero k] in
theorem Letters.replicate (s : X.PropertyS) (n : ℕ) : Letters (List.replicate n X) := by
  intro Y h
  rw [(List.mem_replicate.mp h).2]
  exact s

theorem sum_eq_zero_iff (l : Letters L) (r : Reduced L) :
    (L.map classOf).sum = 0 ↔ L = [] := by
  rw [← Model.tensorList_class,class_eq_zero_of_anisotropic_iff (anisotropic l r)]
  constructor
  · intro d
    cases L with
    | nil => rfl
    | cons X L =>
      have a := two_le_globalFPDim_of_class_ne_zero (l X List.mem_cons_self).class_ne_zero
      have b := one_le_fusionGlobalFPDim k (Model.tensorList L).C
      rw [Model.tensorList_dim] at b
      rw [Model.tensorList_dim,List.map_cons,List.prod_cons] at d
      exfalso
      nlinarith
  rintro rfl
  simp [Model.tensorList_dim]

/-- The two positions can coincide in value but must be distinct occurrences. -/
theorem opposite_pair (r : ¬ Reduced L) :
    ∃ X Y T, L.Perm (X :: Y :: T) ∧ classOf X = -classOf Y := by
  rw [Reduced,List.pairwise_iff_forall_sublist] at r
  push Not at r
  obtain ⟨X,Y,h,q⟩ := r
  obtain ⟨T,p⟩ := h.exists_perm_append
  exact ⟨X,Y,T,p,q⟩

omit [CharZero k] in
theorem Letters.remove (l : Letters L) (p : L.Perm (X :: Y :: T)) : Letters T :=
  fun U m => l U (p.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))

theorem cancel (p : L.Perm (X :: Y :: T)) (q : classOf X = -classOf Y) :
    classOf (Model.tensorList L) = classOf (Model.tensorList T) := by
  rw [Model.tensorList_class,Model.tensorList_class,(p.map classOf).sum_eq,
    List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,q,neg_add_cancel_left]

theorem remove_strict (l : Letters L) (p : L.Perm (X :: Y :: T)) :
    fusionGlobalFPDim (C:=(Model.tensorList T).C) k <
      fusionGlobalFPDim (C:=(Model.tensorList L).C) k := by
  have a := two_le_globalFPDim_of_class_ne_zero
    (l X (p.mem_iff.mpr List.mem_cons_self)).class_ne_zero
  have b := two_le_globalFPDim_of_class_ne_zero
    (l Y (p.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))).class_ne_zero
  have c := one_le_fusionGlobalFPDim k (Model.tensorList T).C
  rw [Model.tensorList_dim] at c
  rw [Model.tensorList_dim,Model.tensorList_dim,(p.map _).prod_eq,
    List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mul_assoc]
  exact lt_mul_of_one_lt_left (by linarith) (by nlinarith)

theorem anisotropic_iff (l : Letters L) :
    IsCompletelyAnisotropic k (Model.tensorList L).C ↔ Reduced L := by
  refine ⟨?_,anisotropic l⟩
  intro a
  by_contra r
  obtain ⟨X,Y,T,p,q⟩ := opposite_pair r
  exact (remove_strict l p).not_ge
    ((anisotropic_iff_minimal_dimension _).mp a _ (cancel p q))

/-- An actual word of the original factors represents the terminal class. -/
theorem reduced_form {L : List (Model k)} (l : Letters L) :
    ∃ T, Letters T ∧ Reduced T ∧ T.Subperm L ∧
      classOf (Model.tensorList L) = classOf (Model.tensorList T) := by
  by_cases r : Reduced L
  · exact ⟨L,l,r,List.Subperm.refl _,rfl⟩
  obtain ⟨X,Y,U,p,q⟩ := opposite_pair r
  obtain ⟨T,t,w,s,e⟩ := reduced_form (l.remove p)
  exact ⟨T,t,w,s.trans (List.subperm_cons_self.trans
    (List.subperm_cons_self.trans p.symm.subperm)),
    (cancel p q).trans e⟩
termination_by L.length
decreasing_by rw [p.length_eq];simp

end PropertySProduct

namespace Model.PropertyS
open PropertySProduct

theorem power_anisotropic_iff (s : X.PropertyS) (n : ℕ) :
    IsCompletelyAnisotropic k (X.tensorPower n).C ↔
      n ≤ 1 ∨ classOf X ≠ -classOf X := by
  rw [tensorPower,anisotropic_iff (Letters.replicate s n),Reduced,List.pairwise_replicate]

theorem power_minimal (s : X.PropertyS) (ne : classOf X ≠ -classOf X) (n : ℕ)
    (e : n • classOf X = classOf Y) :
    fusionGlobalFPDim (C:=X.C) k ^ n ≤ fusionGlobalFPDim (C:=Y.C) k := by
  have a := (s.power_anisotropic_iff n).mpr (Or.inr ne)
  rw [← tensorPower_dim]
  exact (anisotropic_iff_minimal_dimension _).mp a Y ((tensorPower_class X n).trans e)

theorem order_zero (s : X.PropertyS) (ne : classOf X ≠ -classOf X) :
    addOrderOf (classOf X) = 0 := by
  rw [addOrderOf_eq_zero_iff']
  intro n pos e
  have r : Reduced (List.replicate n X) := List.pairwise_replicate.mpr (Or.inr ne)
  have q := (sum_eq_zero_iff (Letters.replicate s n) r).mp
    (by rw [List.map_replicate,List.sum_replicate,e])
  exact pos.ne' ((List.replicate_eq_nil_iff _).mp q)

/-- Self-reversal is exactly order two. -/
theorem order_two_iff (s : X.PropertyS) :
    addOrderOf (classOf X) = 2 ↔ Nonempty (LinearBraidedEquivalence k X.C X.reverse.C) := by
  rw [← s.neg_iff s,addOrderOf_eq_prime_iff,two_smul,and_iff_left s.class_ne_zero,
    eq_neg_iff_add_eq_zero]

/-- Otherwise the Witt class has infinite order. -/
theorem infinite_order_iff (s : X.PropertyS) :
    addOrderOf (classOf X) = 0 ↔ ¬ Nonempty (LinearBraidedEquivalence k X.C X.reverse.C) := by
  constructor
  · intro h e
    exact (by decide : (0 : ℕ) ≠ 2) (h.symm.trans (s.order_two_iff.mpr e))
  rw [← s.neg_iff s]
  exact s.order_zero

end Model.PropertyS
end CatLib.Witt
