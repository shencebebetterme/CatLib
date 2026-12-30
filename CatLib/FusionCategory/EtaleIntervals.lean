/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:24:58 +08:00
-/
module

public import CatLib.CategoryTheory.RetractImage
public import CatLib.FusionCategory.EtaleImage
public import Mathlib.Order.Cover

/-! # Subalgebras under fully faithful braided tensor functors

Any map of connected étale algebras is split monic on underlying
objects. A fully faithful functor with idempotent complete source
therefore contains every subalgebra of every algebra in its image.
This uses no hypothesis on characteristic or algebraic closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)

/-- The image on connected étale algebras is closed under subalgebras. -/
theorem isLowerSet_range_mapEmbedding :
    IsLowerSet (Set.range (mapEmbedding (k := k) F ff)) := by
  rintro _ y le ⟨x,rfl⟩
  revert le
  refine Quotient.inductionOn₂ x y ?_
  intro X Y le
  have a : IsConnectedEtaleAlgebraObject k X.obj.X := X.property
  have b : IsConnectedEtaleAlgebraObject k Y.obj.X := Y.property
  obtain ⟨f,h⟩ := (of_le_of_iff b (a.map F ff)).mp le
  let := b.splitMono f (a.map F ff).not_isZero
  exact (mapEmbedding_range_iff F ff b).mpr
    (mem_essImage_of_retract ff (X := X.obj.X) ⟨f,retraction f,by simp⟩)

/-- A fully faithful braided functor identifies the entire lower
interval at each connected étale algebra. -/
def mapEmbeddingIic (x : CondensableAlgebraClass k C) :
    Set.Iic x ≃o Set.Iic (mapEmbedding F ff x) := by
  let E := mapEmbedding (k := k) F ff
  let f (y : Set.Iic x) : Set.Iic (E x) := ⟨E y.val,E.monotone y.property⟩
  have inj : Function.Injective f := fun y z h =>
    Subtype.ext (E.injective (congrArg Subtype.val h))
  let e : Set.Iic x ↪o Set.Iic (E x) :=
    ⟨⟨f,inj⟩,fun {y z} => show E y.val ≤ E z.val ↔ y.val ≤ z.val from E.le_iff_le⟩
  refine OrderIso.ofSurjective e ?_
  rintro ⟨y,hy⟩
  obtain ⟨z,hz⟩ := isLowerSet_range_mapEmbedding F ff hy ⟨x,rfl⟩
  exact ⟨⟨z,E.le_iff_le.mp (hz.le.trans hy)⟩,Subtype.ext hz⟩

@[simp] theorem mapEmbeddingIic_val (x : CondensableAlgebraClass k C) (y : Set.Iic x) :
    (mapEmbeddingIic F ff x y).val = mapEmbedding F ff y.val := rfl

/-- A strict step has no proper intermediate algebra exactly when its
image has none, including intermediate algebras in the target category. -/
theorem mapEmbedding_covBy_iff (x y : CondensableAlgebraClass k C) :
    mapEmbedding F ff x ⋖ mapEmbedding F ff y ↔ x ⋖ y :=
  (isLowerSet_range_mapEmbedding F ff).ordConnected.apply_covBy_apply_iff (mapEmbedding F ff)

end CatLib.CondensableAlgebraClass
