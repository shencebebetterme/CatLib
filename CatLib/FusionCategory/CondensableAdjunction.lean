/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:49:16 +08:00
-/
module

public import CatLib.FusionCategory.EtaleAdjoint
public import CatLib.CategoryTheory.Semisimple.RightAdjoint
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.Order.GaloisConnection.Basic

/-! # Restriction of connected étale algebras

For a fully faithful braided tensor functor the adjunction on algebra
objects restricts to connected étale algebras. On isomorphism classes
the right adjoint selects the largest subalgebra lying in the image.
For a fusion subcategory this recovers the part of the algebra supported
on the corresponding simple objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D] [FusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]

/-- Restriction of the right adjoint to the full categories of connected
étale algebras. The left adjoint need not be fully faithful here. -/
def rightAdjointFunctor : (condensableAlgebras k D).FullSubcategory ⥤
    (condensableAlgebras k C).FullSubcategory :=
  (condensableAlgebras k C).lift ((condensableAlgebras k D).ι ⋙ R.mapMon)
    fun A => IsConnectedEtaleAlgebraObject.rightAdjoint a (A := A.obj.X) A.property

/-- The induced order map between algebra classes. -/
def rightAdjoint : CondensableAlgebraClass k D →o CondensableAlgebraClass k C where
  toFun := (ThinSkeleton.map (rightAdjointFunctor a)).obj
  monotone' := (ThinSkeleton.map (rightAdjointFunctor a)).monotone

@[simp] theorem rightAdjoint_of {A : D} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) :
    rightAdjoint a (of h) = of (h.rightAdjoint a) := rfl

variable [F.Additive] (ff : F.FullyFaithful)

/-- The full adjunction, with its bijections on algebra homomorphisms. -/
def mapAdjunction :
    mapFunctor (k := k) F ff ⊣ rightAdjointFunctor a :=
  a.mapMon.restrictFullyFaithful (condensableAlgebras k C).fullyFaithfulι
    (condensableAlgebras k D).fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- An algebra from the subcategory embeds in the ambient algebra if
and only if it embeds in the restriction. -/
theorem mapEmbedding_gc :
    GaloisConnection (mapEmbedding (k := k) F ff) (rightAdjoint a) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro A B
  exact (mapAdjunction (k := k) a ff).homEquiv A B |>.nonempty_congr

/-- On the image the restriction is inverse to the algebra embedding. -/
def mapEmbedding_coinsertion :
    GaloisCoinsertion (mapEmbedding (k := k) F ff) (rightAdjoint a) :=
  (mapEmbedding_gc a ff).toGaloisCoinsertion fun _ =>
    (mapEmbedding F ff).le_iff_le.mp ((mapEmbedding_gc a ff).l_u_le _)

@[simp] theorem rightAdjoint_mapEmbedding (x : CondensableAlgebraClass k C) :
    rightAdjoint a (mapEmbedding F ff x) = x :=
  (mapEmbedding_coinsertion a ff).u_l_eq x

/-- The largest subalgebra of a class lying in the essential image.
It exists without a choice of adjunction in the statement. -/
theorem exists_greatest (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) (y : CondensableAlgebraClass k D) :
    ∃ x, IsGreatest {z | z ∈ Set.range (mapEmbedding (k := k) F ff) ∧ z ≤ y} x := by
  let := SimpleClass.fintype k C
  obtain ⟨R,⟨h⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  let := h.rightAdjointLaxMonoidal
  have g := mapEmbedding_gc (k := k) h ff
  refine ⟨_, ⟨Set.mem_range_self _, g.l_u_le y⟩, ?_⟩
  rintro _ ⟨⟨x,rfl⟩,le⟩
  exact (mapEmbedding F ff).monotone ((g x y).mp le)

end CatLib.CondensableAlgebraClass
