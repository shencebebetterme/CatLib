/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 09:32:31 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.InvertibleMap

/-! # Invertible classes and strong monoidal functors -/

@[expose] public section
noncomputable section
namespace CatLib.IsTensorInvertible
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {X Y : C}

/-- An invertible object, viewed as a unit of the skeleton. -/
def classOf (h : IsTensorInvertible X) : (Skeleton C)ˣ := ((isTensorInvertible_iff_isUnit X).mp h).unit

@[simp] theorem classOf_val (h : IsTensorInvertible X) : (classOf h).val = toSkeleton X := rfl

theorem classOf_eq_iff (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    hx.classOf = hy.classOf ↔ Nonempty (X ≅ Y) :=
  Units.ext_iff.trans toSkeleton_eq_toSkeleton_iff

theorem classOf_eq_one_iff (hx : IsTensorInvertible X) :
    hx.classOf = 1 ↔ Nonempty (X ≅ 𝟙_ C) :=
  Units.ext_iff.trans (toSkeleton_eq_toSkeleton_iff (X := X) (Y := 𝟙_ C))

theorem classOf_tensor (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    (hx.tensor hy).classOf = hx.classOf * hy.classOf :=
  Units.ext (Skeleton.toSkeleton_tensorObj X Y)

/-- A representative of a unit of the skeleton is tensor-invertible. -/
theorem _root_.CatLib.TensorIdentityAut.invertibleRepresentative (u : (Skeleton C)ˣ) :
    IsTensorInvertible ((fromSkeleton C).obj u.val) := by
  rw [isTensorInvertible_iff_isUnit, toSkeleton_fromSkeleton_obj]
  exact u.isUnit

@[simp] theorem classOf_representative (u : (Skeleton C)ˣ) :
    (CatLib.TensorIdentityAut.invertibleRepresentative u).classOf = u :=
  Units.ext (toSkeleton_fromSkeleton_obj _)

theorem exists_rep (u : (Skeleton C)ˣ) : ∃ X : C, ∃ h : IsTensorInvertible X, h.classOf = u :=
  ⟨_,CatLib.TensorIdentityAut.invertibleRepresentative u,classOf_representative u⟩

section
local notation "rep" => CatLib.TensorIdentityAut.invertibleRepresentative
variable {G : Type*} [Group G] (f : ∀ {A : C}, IsTensorInvertible A → G)
    (congr : ∀ {A B : C} (a : IsTensorInvertible A) (b : IsTensorInvertible B),
      (A ≅ B) → f a = f b)
    (mul : ∀ {A B : C} (a : IsTensorInvertible A) (b : IsTensorInvertible B),
      f (a.tensor b) = f a * f b)

/-- Descend a multiplicative invariant of invertible objects to their group. -/
def descend : (Skeleton C)ˣ →* G :=
  MonoidHom.mk' (fun u => f (rep u)) fun u v => by
    rw [← mul (rep u) (rep v)]
    apply congr (rep (u * v)) ((rep u).tensor (rep v))
    apply Classical.choice
    apply (classOf_eq_iff (rep (u * v)) ((rep u).tensor (rep v))).mp
    rw [classOf_tensor (rep u) (rep v),classOf_representative,
      classOf_representative,classOf_representative]

theorem descend_apply (a : IsTensorInvertible X) : descend f congr mul a.classOf = f a :=
  congr (rep a.classOf) a ((classOf_eq_iff (rep a.classOf) a).mp
    (classOf_representative _)).some

end

/-- The group of invertible classes is trivial if and only if each
invertible object is isomorphic to the unit. -/
theorem subsingleton_iff :
    Subsingleton (Skeleton C)ˣ ↔ ∀ X : C, IsTensorInvertible X → Nonempty (X ≅ 𝟙_ C) := by
  constructor
  · exact fun h _ hx => hx.classOf_eq_one_iff.mp (h.elim _ _)
  intro h
  have trivial (u : (Skeleton C)ˣ) : u = 1 := by
    obtain ⟨X,hx,rfl⟩ := exists_rep u
    exact hx.classOf_eq_one_iff.mpr (h X hx)
  exact ⟨fun u v => (trivial u).trans (trivial v).symm⟩

variable (F : C ⥤ D) [F.Monoidal]

/-- Compute the homomorphism on classes using any chosen representative. -/
theorem map_classOf (hx : IsTensorInvertible X) :
    (Units.map (Skeleton.monoidHom F)) hx.classOf = (hx.map F).classOf := by
  apply Units.ext
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨F.mapIso ((skeletonEquivalence C).counitIso.app X)⟩

/-- A monoidal functor induces an injection on groups of invertible
classes exactly when it detects the unit among invertibles. -/
theorem map_injective_iff :
    Function.Injective (Units.map (Skeleton.monoidHom F)) ↔
      ∀ X, IsTensorInvertible X → Nonempty (F.obj X ≅ 𝟙_ D) → Nonempty (X ≅ 𝟙_ C) := by
  rw [injective_iff_map_eq_one]
  constructor
  · intro h X hx t
    exact hx.classOf_eq_one_iff.mp (h hx.classOf (by
      rw [map_classOf]
      exact (hx.map F).classOf_eq_one_iff.mpr t))
  · intro h u hu
    obtain ⟨X,hx,rfl⟩ := exists_rep u
    rw [map_classOf] at hu
    exact hx.classOf_eq_one_iff.mpr (h _ hx ((hx.map F).classOf_eq_one_iff.mp hu))

theorem map_injective [F.Full] [F.Faithful] :
    Function.Injective (Units.map (Skeleton.monoidHom F)) := by
  apply (map_injective_iff F).mpr
  rintro X _ ⟨e⟩
  exact ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩

end CatLib.IsTensorInvertible
