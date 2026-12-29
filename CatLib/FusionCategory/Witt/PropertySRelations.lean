/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:29:29 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertySPowers
public import Mathlib.Algebra.CharP.Two

/-! # Complete Witt relations for arbitrary finite products of property S factors

The signed multiplicity of a non-self-reverse class and the parity of a
self-reverse class are the full list of invariants. In particular this
accounts for repeated occurrences of the same order-two generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.PropertySProduct
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Model k} {L M : List (Model k)}

/-- Multiplicity of a braided class minus that of its reverse. -/
def signedMultiplicity (L : List (Model k)) (x : WittGroup k) : ℤ :=
  ((L.map classOf).count x : ℤ) - (L.map classOf).count (-x)

theorem signedMultiplicity_append (L M : List (Model k)) (x : WittGroup k) :
    signedMultiplicity (L ++ M) x = signedMultiplicity L x + signedMultiplicity M x := by
  simp only [signedMultiplicity,List.map_append,List.count_append,Nat.cast_add]
  abel

theorem signedMultiplicity_reverse (L : List (Model k)) (x : WittGroup k) :
    signedMultiplicity (L.map Model.reverse) x = -signedMultiplicity L x := by
  have e : (L.map Model.reverse).map classOf = (L.map classOf).map Neg.neg := by
    simp [List.map_map,Function.comp_def]
  have h (y : WittGroup k) : ((L.map classOf).map Neg.neg).count y =
      (L.map classOf).count (-y) := by
    simpa using List.count_map_of_injective (L.map classOf) Neg.neg neg_injective (-y)
  rw [signedMultiplicity,e,h,h,neg_neg,signedMultiplicity,neg_sub]

theorem signedMultiplicity_perm {T : List (Model k)} (p : L.Perm T) (x : WittGroup k) :
    signedMultiplicity L x = signedMultiplicity T x := by
  simp only [signedMultiplicity,(p.map classOf).count_eq]

theorem signedMultiplicity_cancel (q : classOf X = -classOf Y) (x : WittGroup k) :
    signedMultiplicity (X :: Y :: L) x = signedMultiplicity L x := by
  simp only [signedMultiplicity,List.map_cons,List.count_cons,beq_iff_eq,q,neg_neg,
    neg_eq_iff_eq_neg]
  omega

/-- Multiplicity modulo two, used only on the self-reverse classes. -/
def parityMultiplicity (L : List (Model k)) (x : WittGroup k) : ZMod 2 :=
  (L.map classOf).count x

theorem parityMultiplicity_append (L M : List (Model k)) (x : WittGroup k) :
    parityMultiplicity (L ++ M) x = parityMultiplicity L x + parityMultiplicity M x := by
  simp [parityMultiplicity,List.count_append]

theorem parityMultiplicity_reverse (L : List (Model k)) (x : WittGroup k) (h : x = -x) :
    parityMultiplicity (L.map Model.reverse) x = -parityMultiplicity L x := by
  have e : (L.map Model.reverse).map classOf = (L.map classOf).map Neg.neg := by
    simp [List.map_map,Function.comp_def]
  have u : ((L.map classOf).map Neg.neg).count x = (L.map classOf).count x := by
    simpa only [← h] using List.count_map_of_injective (L.map classOf) Neg.neg neg_injective x
  rw [parityMultiplicity,e,u,CharTwo.neg_eq,parityMultiplicity]

theorem parityMultiplicity_perm {T : List (Model k)} (p : L.Perm T) (x : WittGroup k) :
    parityMultiplicity L x = parityMultiplicity T x := by
  rw [parityMultiplicity,parityMultiplicity,(p.map classOf).count_eq]

theorem parityMultiplicity_cancel (q : classOf X = -classOf Y) (x : WittGroup k) (h : x = -x) :
    parityMultiplicity (X :: Y :: L) x = parityMultiplicity L x := by
  have eq : classOf X = x ↔ classOf Y = x := by
    rw [q,neg_eq_iff_eq_neg,← h]
  simp only [parityMultiplicity,List.map_cons,List.count_cons,beq_iff_eq,eq,Nat.cast_add,
    add_assoc,CharTwo.add_self_eq_zero,add_zero]

private theorem empty_of_reduced (r : Reduced L)
    (h : ∀ x, signedMultiplicity L x = 0 ∧ (x = -x → parityMultiplicity L x = 0)) :
    L = [] := by
  cases L with
  | nil => rfl
  | cons X L =>
    have t := (List.pairwise_cons.mp r).1
    have p : (L.map classOf).count (-classOf X) = 0 := by
      apply List.count_eq_zero_of_not_mem
      rintro m
      obtain ⟨Y,my,e⟩ := List.mem_map.mp m
      exact t Y my (by rw [e,neg_neg])
    obtain ⟨a,b⟩ := h (classOf X)
    by_cases u : classOf X = -classOf X
    · rw [← u] at p
      simpa [parityMultiplicity,List.count_cons,p] using b u
    simp [signedMultiplicity,p,u] at a
    omega

/-- The empty class test counts every opposite pair and the parity of
each order-two letter. -/
theorem zero_iff {L : List (Model k)} (l : Letters L) :
    classOf (Model.tensorList L) = 0 ↔
      ∀ x, signedMultiplicity L x = 0 ∧ (x = -x → parityMultiplicity L x = 0) := by
  by_cases r : Reduced L
  · rw [Model.tensorList_class,sum_eq_zero_iff l r]
    exact ⟨fun e x => by simp [e,signedMultiplicity,parityMultiplicity],empty_of_reduced r⟩
  obtain ⟨X,Y,T,p,q⟩ := opposite_pair r
  rw [cancel p q,zero_iff (l.remove p)]
  refine forall_congr' fun x => ?_
  rw [signedMultiplicity_perm p,signedMultiplicity_cancel q,parityMultiplicity_perm p]
  exact and_congr_right fun _ => forall_congr' fun h => by rw [parityMultiplicity_cancel q x h]
termination_by L.length
decreasing_by rw [p.length_eq];simp

/-- Equality of the two sets of multiplicities detects Witt equivalence. -/
theorem equal_iff (l : Letters L) (m : Letters M) :
    classOf (Model.tensorList L) = classOf (Model.tensorList M) ↔
      ∀ x, signedMultiplicity L x = signedMultiplicity M x ∧
        (x = -x → parityMultiplicity L x = parityMultiplicity M x) := by
  have e : classOf (Model.tensorList (L ++ M.map Model.reverse)) =
      classOf (Model.tensorList L) - classOf (Model.tensorList M) := by
    simp [List.map_map,Function.comp_def,sub_eq_add_neg]
    simpa only [List.map_map,Function.comp_def] using (List.sum_neg (M.map classOf)).symm
  rw [← sub_eq_zero,← e,zero_iff (l.append m.reverse)]
  refine forall_congr' fun x => ?_
  rw [signedMultiplicity_append,signedMultiplicity_reverse,add_neg_eq_zero]
  exact and_congr_right fun _ => forall_congr' fun h => by
    rw [parityMultiplicity_append,parityMultiplicity_reverse M x h,add_neg_eq_zero]

/-- No generator in the given word is self-reverse. -/
def Oriented (L : List (Model k)) : Prop := ∀ X ∈ L, classOf X ≠ -classOf X

theorem Oriented.parity (r : Oriented L) {x : WittGroup k} (h : x = -x) :
    parityMultiplicity L x = 0 := by
  have e : x ∉ L.map classOf := by
    intro m
    obtain ⟨X,n,rfl⟩ := List.mem_map.mp m
    exact r X n h
  simp [parityMultiplicity,List.count_eq_zero_of_not_mem e]

theorem equal_iff_signed (l : Letters L) (m : Letters M) (a : Oriented L) (b : Oriented M) :
    classOf (Model.tensorList L) = classOf (Model.tensorList M) ↔
      ∀ x, signedMultiplicity L x = signedMultiplicity M x := by
  rw [equal_iff l m]
  exact forall_congr' fun _ => and_iff_left (fun h => (a.parity h).trans (b.parity h).symm)

end CatLib.Witt.PropertySProduct
