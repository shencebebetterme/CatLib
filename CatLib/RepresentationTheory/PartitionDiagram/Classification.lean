/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:33:31 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Shape

/-! # Indecomposables at every parameter of the symmetric group interpolation -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

/-- Isomorphism classes of nonzero indecomposable objects, without any
requirement that the category be abelian. -/
abbrev IndecomposableClass (C : Type*) [Category* C] [Preadditive C] [HasBinaryBiproducts C] :=
  Skeleton (ObjectProperty.FullSubcategory (Indecomposable : ObjectProperty C))

namespace IndecomposableClass
variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

def of {X : C} (i : Indecomposable X) : IndecomposableClass C :=
  toSkeleton (⟨X,i⟩ : ObjectProperty.FullSubcategory (Indecomposable : ObjectProperty C))

theorem of_eq_iff {X Y : C} (i : Indecomposable X) (j : Indecomposable Y) :
    of i = of j ↔ Nonempty (X ≅ Y) := by
  change toSkeleton _ = toSkeleton _ ↔ _
  rw [toSkeleton_eq_toSkeleton_iff]
  exact ⟨Nonempty.map (ObjectProperty.ι (Indecomposable : ObjectProperty C)).mapIso,
    fun ⟨e⟩ => ⟨ObjectProperty.isoMk (Indecomposable : ObjectProperty C)
      (X := ⟨X,i⟩) (Y := ⟨Y,j⟩) e⟩⟩

end IndecomposableClass

namespace PartitionDiagram
variable {k : Type} [Field k] [CharZero k] {t : k} {V : DeligneRep t} {m n : ℕ}

theorem HasShape.size {p : Nat.Partition n} {q : Nat.Partition m}
    (h : HasShape V p) (l : HasShape V q) : n = m := by
  obtain ⟨r,a⟩ := h
  obtain ⟨s,b⟩ := l
  have x := minimal_of_symbol_ne_zero r (by rw [a]; exact Specht.projector_ne_zero k p)
  have y := minimal_of_symbol_ne_zero s (by rw [b]; exact Specht.projector_ne_zero k q)
  exact le_antisymm (le_of_not_gt fun e => (x (standard t m) (by simpa using e)).false s)
    (le_of_not_gt fun e => (y (standard t n) (by simpa using e)).false r)

theorem HasShape.unique {p q : Nat.Partition n} (h : HasShape V p) (l : HasShape V q) :
    p = q := by
  obtain ⟨r,a⟩ := h
  obtain ⟨s,b⟩ := l
  let R := standard t n
  by_contra ne
  have z := Specht.orthogonal k ne (symbol R (s.r ≫ r.i))
  rw [← a, ← b, ← symbol_comp, ← symbol_comp] at z
  simp only [Category.assoc, s.retract_assoc, r.retract_assoc] at z
  have d : symbol R (r.r ≫ r.i) = symbol R (s.r ≫ r.i) * symbol R (r.r ≫ s.i) := by
    rw [← symbol_comp, Category.assoc, s.retract_assoc]
  exact Specht.projector_ne_zero k p (by rw [← a,d,z,zero_mul])

/-- A choice of the object denoted by Xλ in EGNO, characterized by
the image of its minimal-row idempotent. -/
def labeled (t : k) (p : Nat.Partition n) : DeligneRep t := (exists_of_shape t p).choose

theorem labeled_indecomposable (t : k) (p : Nat.Partition n) : Indecomposable (labeled t p) :=
  (exists_of_shape t p).choose_spec.1

theorem labeled_shape (t : k) (p : Nat.Partition n) : HasShape (labeled t p) p :=
  (exists_of_shape t p).choose_spec.2

/-- All ordinary partitions, with the number being partitioned retained. -/
abbrev Shapes := Σ n : ℕ, Nat.Partition n

def labeledClass (t : k) (p : Shapes) : IndecomposableClass (DeligneRep t) :=
  .of (labeled_indecomposable t p.2)

theorem labeled_injective (t : k) : Function.Injective (labeledClass t) := by
  rintro ⟨n,p⟩ ⟨m,q⟩ e
  obtain ⟨a⟩ := (IndecomposableClass.of_eq_iff (labeled_indecomposable t p)
    (labeled_indecomposable t q)).mp e
  have h := (labeled_shape t p).of_iso a
  have l := labeled_shape t q
  obtain rfl := h.size l
  rw [h.unique l]

theorem labeled_surjective [IsAlgClosed k] (t : k) : Function.Surjective (labeledClass t) := by
  intro c
  let V := (fromSkeleton _).obj c
  obtain ⟨n,p,h⟩ := shape_of_indecomposable V.property
  refine ⟨⟨n,p⟩,?_⟩
  exact ((IndecomposableClass.of_eq_iff (labeled_indecomposable t p) V.property).mpr
    (iso_of_shape (labeled_indecomposable t p) V.property (labeled_shape t p) h)).trans
    (toSkeleton_fromSkeleton_obj c)

/-- EGNO 9.12.5(i), the classification of indecomposables by partitions.
The parameter is arbitrary, even when the category fails to be abelian. -/
def classification [IsAlgClosed k] (t : k) : Shapes ≃ IndecomposableClass (DeligneRep t) :=
  Equiv.ofBijective (labeledClass t) ⟨labeled_injective t,labeled_surjective t⟩

theorem classification_apply [IsAlgClosed k] (t : k) (p : Nat.Partition n) :
    classification t ⟨n,p⟩ = .of (labeled_indecomposable t p) := rfl

end PartitionDiagram
end CatLib
