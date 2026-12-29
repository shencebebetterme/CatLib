/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:09:36 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FibonacciPowers

/-! # Complete relations between finite products of Fibonacci categories

The only cancellations are between mutually reverse braided categories.
Consequently the signed multiplicities of the individual braided classes
detect equality in the Witt group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.FibonacciProduct
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
variable {X Y : Model k} {L M : List (Model k)}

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

private theorem empty_of_reduced (red : Reduced L)
    (h : ∀ x, signedMultiplicity L x = 0) : L = [] := by
  by_contra ne
  obtain ⟨X,m⟩ := List.exists_mem_of_ne_nil L ne
  have p := List.count_pos_iff.mpr (List.mem_map_of_mem (f:=classOf) m)
  have eq := h (classOf X)
  unfold signedMultiplicity at eq
  obtain ⟨Y,n,q⟩ := List.mem_map.mp (List.count_pos_iff.mp
    (show 0 < (L.map classOf).count (-classOf X) by omega))
  exact red Y n X m q

/-- Exact vanishing test, with no hypothesis on the relative orientations. -/
theorem zero_iff {L : List (Model k)} (letters : Letters L) :
    classOf (Model.tensorList L) = 0 ↔ ∀ x, signedMultiplicity L x = 0 := by
  by_cases red : Reduced L
  · rw [Model.tensorList_class,sum_eq_zero_iff letters red]
    exact ⟨fun e x => by simp [e,signedMultiplicity],empty_of_reduced red⟩
  unfold Reduced at red
  push Not at red
  obtain ⟨X,m,Y,n,q⟩ := red
  obtain ⟨T,h,t,z⟩ := remove_pair letters m n q
  rw [z,zero_iff h]
  exact forall_congr' fun x => by
    rw [signedMultiplicity_perm t,signedMultiplicity_cancel q]
termination_by L.length
decreasing_by rw [t.length_eq]; simp

omit [IsAlgClosed k] [CharZero k] in
theorem Letters.append (l : Letters L) (m : Letters M) : Letters (L ++ M) := by
  intro X h
  exact (List.mem_append.mp h).elim (l X) (m X)

omit [IsAlgClosed k] [CharZero k] in
theorem Letters.reverse (l : Letters L) : Letters (L.map Model.reverse) := by
  intro X h
  obtain ⟨Y,m,rfl⟩ := List.mem_map.mp h
  exact l Y m

/-- Any two finite words are Witt equivalent exactly when the signed
multiplicity of every braided class is the same. -/
theorem equal_iff (l : Letters L) (m : Letters M) :
    classOf (Model.tensorList L) = classOf (Model.tensorList M) ↔
      ∀ x, signedMultiplicity L x = signedMultiplicity M x := by
  have e : classOf (Model.tensorList (L ++ M.map Model.reverse)) =
      classOf (Model.tensorList L) - classOf (Model.tensorList M) := by
    simp [List.map_map,Function.comp_def,sub_eq_add_neg]
    simpa only [List.map_map,Function.comp_def] using (List.sum_neg (M.map classOf)).symm
  rw [← sub_eq_zero,← e,zero_iff (l.append m.reverse)]
  exact forall_congr' fun x => by
    rw [signedMultiplicity_append,signedMultiplicity_reverse,add_neg_eq_zero]

/-- An integer power represented by a word with the given signed multiplicities. -/
theorem integer_power (N : X.IsFibonacciType) (m : ℤ) :
    ∃ L, Letters L ∧ classOf (Model.tensorList L) = m • classOf X ∧
      signedMultiplicity L (classOf X) = m ∧
      ∀ x, classOf X ≠ x → classOf X ≠ -x → signedMultiplicity L x = 0 := by
  let p := m.toNat
  let q := (-m).toNat
  have e : (p : ℤ) - (q : ℤ) = m := by unfold p q; omega
  have l := (replicate (X:=X) N p).1
  have r := (replicate (X:=X) N q).1
  refine ⟨_,l.append r.reverse,?_,?_,?_⟩
  · rw [Model.tensorList_class,List.map_append,List.sum_append,List.map_replicate,
      List.map_replicate,List.map_replicate,List.sum_replicate,List.sum_replicate,
      reverse_class,smul_neg,← sub_eq_add_neg]
    rw [← natCast_zsmul,← natCast_zsmul,← sub_smul,e]
  · rw [signedMultiplicity_append,signedMultiplicity_reverse]
    simpa [signedMultiplicity,List.count_replicate,N.ne_neg,
      sub_eq_add_neg] using e
  intro x u v
  rw [signedMultiplicity_append,signedMultiplicity_reverse]
  simp [signedMultiplicity,List.count_replicate,u,v]

/-- Two rank-two braided classes with distinct underlying tensor forms
generate independent infinite cyclic subgroups. -/
theorem independent (N : X.IsFibonacciType) (M : Y.IsFibonacciType)
    (ne : classOf X ≠ classOf Y) (op : classOf X ≠ -classOf Y) :
    Disjoint (AddSubgroup.zmultiples (classOf X)) (AddSubgroup.zmultiples (classOf Y)) := by
  rw [AddSubgroup.disjoint_def]
  intro z x y
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp x
  obtain ⟨n,t⟩ := AddSubgroup.mem_zmultiples_iff.mp y
  obtain ⟨L,l,zl,ml,_⟩ := integer_power (X:=X) N m
  obtain ⟨R,r,zr,_,mr⟩ := integer_power (X:=Y) M n
  have s := (equal_iff l r).mp (zl.trans (zr.trans t).symm) (classOf X)
  have h : classOf Y ≠ -classOf X := fun a => op (by rw [a,neg_neg])
  rw [ml,mr _ ne.symm h] at s
  rw [s,zero_smul]

end CatLib.Witt.FibonacciProduct
