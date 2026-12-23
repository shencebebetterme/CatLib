/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:58:21 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.FamilyEquivalence
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Simple summands of corresponding families and their multiplicities -/

@[expose] public section
noncomputable section
namespace CatLib.LinearFamilyEquiv
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    {I : Type*} {X : I → C} {Y : I → D} (e : LinearFamilyEquiv k X Y)

/-- Two splittings of the same idempotent under the comparison. -/
structure Pair where
  i : I
  left : C
  right : D
  r : Retract left (X i)
  s : Retract right (Y i)
  eq : e.hom i i (r.r ≫ r.i) = s.r ≫ s.i

def whole (i : I) : e.Pair :=
  ⟨i,_,_,Retract.refl _,Retract.refl _,by simp [Retract.refl,e.id]⟩

def summands : LinearFamilyEquiv k (fun p : e.Pair => p.left) (fun p => p.right) :=
  (e.reindex Pair.i).corners (fun p => p.r) (fun p => p.s) (fun p => p.eq)

variable {e}
theorem Pair.iso_iff (p q : e.Pair) :
    Nonempty (p.left ≅ q.left) ↔ Nonempty (p.right ≅ q.right) :=
  ⟨fun ⟨f⟩ => ⟨e.summands.congr (i:=p) (j:=q) f⟩,
    fun ⟨f⟩ => ⟨e.summands.symm.congr (i:=p) (j:=q) f⟩⟩

theorem Pair.scalar (p : e.Pair) :
    Function.Bijective (algebraMap k (End p.left)) ↔
      Function.Bijective (algebraMap k (End p.right)) :=
  e.summands.scalar_iff p

theorem Pair.dimension (p : e.Pair) (i : I) :
    Module.finrank k (X i ⟶ p.left) = Module.finrank k (Y i ⟶ p.right) :=
  (e.summands.hom (e.whole i) p).finrank_eq

variable (k X) in
/-- Classes of Schur objects occurring in the given family. -/
def Classes : Set (Skeleton C) :=
  {x | ∃ (i : I) (U : C), Nonempty (Retract U (X i)) ∧
    Function.Bijective (algebraMap k (End U)) ∧ toSkeleton U = x}

variable (e)
theorem matching [IsIdempotentComplete D] (x : Classes k X) :
    ∃ p : e.Pair, toSkeleton p.left = x.val ∧ Function.Bijective (algebraMap k (End p.left)) := by
  obtain ⟨i,U,⟨r⟩,h,w⟩ := x.property
  obtain ⟨V,s,t⟩ := e.split r
  exact ⟨⟨i,U,V,r,s,t⟩,w,h⟩

theorem reverse_matching [IsIdempotentComplete C] (y : Classes k Y) :
    ∃ p : e.Pair, toSkeleton p.right = y.val ∧ Function.Bijective (algebraMap k (End p.right)) := by
  obtain ⟨i,V,⟨s⟩,h,w⟩ := y.property
  obtain ⟨U,r,t⟩ := e.symm.split s
  have z : e.hom i i (r.r ≫ r.i) = s.r ≫ s.i := by
    rw [← t]; exact (e.hom i i).apply_symm_apply _
  exact ⟨⟨i,U,V,r,s,z⟩,w,h⟩

variable [IsIdempotentComplete D] [IsIdempotentComplete C]
def partner (x : Classes k X) : Classes k Y :=
  let p := (e.matching x).choose
  ⟨toSkeleton p.right,p.i,p.right,⟨p.s⟩,p.scalar.mp (e.matching x).choose_spec.2,rfl⟩

omit [IsIdempotentComplete C] in
theorem partner_iff (x : Classes k X) (p : e.Pair) :
    (e.partner x).val = toSkeleton p.right ↔ x.val = toSkeleton p.left := by
  let q := (e.matching x).choose
  change toSkeleton q.right = _ ↔ _
  have h : toSkeleton q.left = x.val := (e.matching x).choose_spec.1
  rw [← h,toSkeleton_eq_toSkeleton_iff,toSkeleton_eq_toSkeleton_iff,q.iso_iff]

def classEquiv : Classes k X ≃ Classes k Y :=
  Equiv.ofBijective e.partner (by
    constructor
    · intro x y h
      apply Subtype.ext
      let p := (e.matching y).choose
      have q := (e.partner_iff x p).mp (congrArg Subtype.val h)
      exact q.trans (e.matching y).choose_spec.1
    · intro y
      obtain ⟨p,t,h⟩ := e.reverse_matching y
      let x : Classes k X := ⟨toSkeleton p.left,p.i,p.left,⟨p.r⟩,p.scalar.mpr h,rfl⟩
      exact ⟨x,Subtype.ext (((e.partner_iff x p).mpr rfl).trans t)⟩)

theorem multiplicity (i : I) (x : Classes k X) {U : C} {V : D}
    (u : toSkeleton U = x.val) (v : toSkeleton V = (e.classEquiv x).val) :
    Module.finrank k (X i ⟶ U) = Module.finrank k (Y i ⟶ V) := by
  let p := (e.matching x).choose
  obtain ⟨f⟩ := toSkeleton_eq_toSkeleton_iff.mp (u.trans (e.matching x).choose_spec.1.symm)
  obtain ⟨g⟩ := toSkeleton_eq_toSkeleton_iff.mp (show toSkeleton V = toSkeleton p.right from v)
  exact (Linear.homCongr k (Iso.refl _) f).finrank_eq.trans
    ((p.dimension i).trans (Linear.homCongr k (Iso.refl _) g).finrank_eq.symm)

end CatLib.LinearFamilyEquiv
