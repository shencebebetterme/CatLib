/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:25:08 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.TransparentSimples
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.InvertibleMap

/-! # The two invertible objects of a slightly degenerate category

If the group of invertible isomorphism classes has order two, its elements
are represented by the tensor unit and the image of the odd line.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperCenter
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [BraidedFusionCategory k C] (s : SuperCenter k C)

include s in
/-- With exactly two invertible isomorphism classes, all invertibles belong
to the image of the super vector spaces. -/
theorem invertible_is_transparent_of_card_two (two : Nat.card (Skeleton C)ˣ = 2)
    {X : C} (inv : IsTensorInvertible X) : ∀ Y, Centralizes X Y := by
  classical
  let G := (Skeleton C)ˣ
  let : Finite G := Nat.finite_of_card_ne_zero (by omega : Nat.card (Skeleton C)ˣ ≠ 0)
  let := Fintype.ofFinite G
  let L := s.F.obj (SVec.oddLine k)
  let l : G := ((isTensorInvertible_iff_isUnit L).mp ((SVec.oddLine_invertible k).map s.F)).unit
  let x : G := ((isTensorInvertible_iff_isUnit X).mp inv).unit
  have distinct : l ≠ 1 := by
    intro eq
    have e : Nonempty (L ≅ 𝟙_ C) := toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val eq)
    exact SVec.oddLine_not_unit k ⟨s.ff.preimageIso (e.some ≪≫ Functor.Monoidal.εIso s.F)⟩
  have pair : ({l, 1} : Finset G) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [distinct, ← Nat.card_eq_fintype_card] using two.le
  have mem : x ∈ ({l, 1} : Finset G) := pair ▸ Finset.mem_univ _
  apply (s.transparent X).mp
  rcases Finset.mem_insert.mp mem with odd | unit
  · exact ⟨SVec.oddLine k, (toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val odd.symm))⟩
  · have e : Nonempty (𝟙_ C ≅ X) := toSkeleton_eq_toSkeleton_iff.mp
        (congrArg Units.val (Finset.mem_singleton.mp unit).symm)
    exact ⟨𝟙_ (SVec k), ⟨(Functor.Monoidal.εIso s.F).symm ≪≫ e.some⟩⟩

end CatLib.SuperCenter
