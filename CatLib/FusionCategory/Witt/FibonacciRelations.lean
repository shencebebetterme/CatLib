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

export PropertySProduct (signedMultiplicity signedMultiplicity_append
  signedMultiplicity_reverse signedMultiplicity_perm signedMultiplicity_cancel)

/-- Exact vanishing test, with no hypothesis on the relative orientations. -/
theorem zero_iff {L : List (Model k)} (letters : Letters L) :
    classOf (Model.tensorList L) = 0 ↔ ∀ x, signedMultiplicity L x = 0 := by
  rw [PropertySProduct.zero_iff letters.propertyS]
  exact forall_congr' fun _ => and_iff_left (fun h => letters.oriented.parity h)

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
      ∀ x, signedMultiplicity L x = signedMultiplicity M x :=
  PropertySProduct.equal_iff_signed l.propertyS m.propertyS l.oriented m.oriented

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
