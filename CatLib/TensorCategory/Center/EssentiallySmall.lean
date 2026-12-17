/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:34:50 +08:00
-/
module

public import CatLib.FusionCategory.Center.UnitHalfBraiding
public import Mathlib.CategoryTheory.EssentiallySmall

/-! # Essential smallness of the Drinfeld center

Naturality determines a half-braiding from its values on a skeleton.
Transporting half-braidings along isomorphisms then supplies a small
family covering the center up to isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory TensorIdentityAut

set_option backward.isDefEq.respectTransparency false
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [EssentiallySmall.{v} C]

/-- A half-braiding on a fixed object is determined by a small family of
morphisms. -/
theorem small_halfBraiding (X : C) : Small.{v} (HalfBraiding X) := by
  let F := fromSkeleton C
  let : Small.{v} (Skeleton C) := (essentiallySmall_iff C).mp ‹EssentiallySmall.{v} C› |>.1
  let restrict : HalfBraiding X → ((A : Skeleton C) → X ⊗ F.obj A ⟶ F.obj A ⊗ X) :=
    fun b A => (b.β (F.obj A)).hom
  apply small_of_injective (f := restrict)
  intro a b h
  have he : a.β = b.β := by
    funext Y
    apply Iso.ext
    let e := fromSkeletonToSkeletonIso Y
    apply (cancel_epi (X ◁ e.hom)).mp
    rw [a.naturality, b.naturality]
    exact congrArg (fun f => f ≫ e.hom ▷ X) (congrFun h (toSkeleton Y))
  cases a
  cases b
  cases he
  rfl

/-- The Drinfeld center of an essentially small monoidal category is
essentially small in the same morphism universe. -/
theorem essentiallySmall_center (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [EssentiallySmall.{v} C] : EssentiallySmall.{v} (Center C) := by
  let F := fromSkeleton C
  let : Small.{v} (Skeleton C) := (essentiallySmall_iff C).mp ‹EssentiallySmall.{v} C› |>.1
  let (A : Skeleton C) : Small.{v} (HalfBraiding (F.obj A)) := small_halfBraiding (F.obj A)
  let obj : (Σ A : Skeleton C, HalfBraiding (F.obj A)) → Skeleton (Center C) :=
    fun z => toSkeleton (⟨F.obj z.1, z.2⟩ : Center C)
  refine (essentiallySmall_iff (Center C)).mpr ⟨small_of_surjective (f := obj) ?_, inferInstance⟩
  intro A
  let Z := (fromSkeleton (Center C)).obj A
  let e := (fromSkeletonToSkeletonIso Z.1).symm
  exact ⟨⟨toSkeleton Z.1, transportHalfBraiding Z.2 e⟩,
    toSkeleton_eq_iff.mpr ⟨(transportCenterIso Z e).symm⟩⟩

end CatLib.FusionCenter
