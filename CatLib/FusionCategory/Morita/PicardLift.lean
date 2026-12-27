/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:29:03 +08:00
-/
module

public import CatLib.FusionCategory.BraidedAutTwist
public import CatLib.FusionCategory.Morita.PicardComparison

/-! # The obstruction to lifting a group action to Picard modules

For a nondegenerate braided fusion category the positive boundary carries
monoidal functors into the Picard groupoid to categorical actions. Every
action class has such a realization and two realizations of a fixed class
are monoidally isomorphic. This identifies the obstruction to existence
with the class in third cohomology with values in the invertible objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u z

namespace BraidedAut
variable {k : Type*} [Field k] {C : Type z} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (max z u)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    {P : Type*} [Category* P] [MonoidalCategory P]
    (E : P ≌ BraidedAut k C) [E.functor.Monoidal]

/-- An equivalent monoidal presentation of the automorphism groupoid
represents every lift class. -/
theorem exists_liftClass_of_equivalence (x : LiftClasses ρ) :
    ∃ (F : Discrete G ⥤ P) (_ : F.Monoidal)
      (h : ∀ g, cls ((F ⋙ E.functor).obj (Discrete.mk g)) = ρ g), liftClass h = x := by
  obtain ⟨D,_,d,rfl⟩ := exists_liftClass x
  let := E.inverseMonoidal
  let F := D ⋙ E.inverse
  have h (g : G) : cls ((F ⋙ E.functor).obj (Discrete.mk g)) = ρ g :=
    ((nonempty_hom_iff _ _).mp ⟨E.counit.app (D.obj (Discrete.mk g))⟩).trans (d g)
  refine ⟨F,inferInstance,h,(liftClass_eq_iff h d).mpr ?_⟩
  exact (MonoidallyIsomorphic.assoc D E.inverse E.functor).trans
    (((MonoidallyIsomorphic.counit E).whiskerLeft D).trans (MonoidallyIsomorphic.rightUnitor D))

end BraidedAut

namespace PicardModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type z} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (max z u)} [Group G] {ρ : G →* BraidedAutEquivClass k C}
    (nd : IsMugerNondegenerate C)

local notation "B" => Equivalence.functor (boundaryEquivalence k C nd)

section
variable {F D : Discrete G ⥤ PicardModule k C}
    (h : ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (F.obj (Discrete.mk g)).cls = ρ g)
    (d : ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (D.obj (Discrete.mk g)).cls = ρ g)

include h in
theorem boundary_lift_cls (g : G) :
    BraidedAut.cls ((F ⋙ B).obj (Discrete.mk g)) = ρ g :=
  (boundaryEquivalence_cls k C nd _).trans (h g)

variable [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F]
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) D]

/-- The class of a monoidal lift to Picard modules. -/
def liftClass : LiftClasses ρ :=
  letI := monoidal k C nd
  letI := boundaryMonoidal k C nd
  BraidedAut.liftClass (boundary_lift_cls (F := F) (ρ := ρ) nd h)

theorem liftClass_eq_iff :
    letI := monoidal k C nd
    liftClass nd h = liftClass nd d ↔ MonoidallyIsomorphic F D := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  unfold liftClass
  rw [BraidedAut.liftClass_eq_iff]
  exact ⟨MonoidallyIsomorphic.cancel B, fun e => e.whiskerRight B⟩

theorem exists_liftClass (x : LiftClasses ρ) :
    letI := monoidal k C nd
    ∃ (P : Discrete G ⥤ PicardModule k C) (_ : P.Monoidal)
      (p : ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (P.obj (Discrete.mk g)).cls = ρ g), liftClass nd p = x := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  obtain ⟨P,m,p,hp⟩ := BraidedAut.exists_liftClass_of_equivalence (boundaryEquivalence k C nd) x
  exact ⟨P,m,fun g => (boundaryEquivalence_cls k C nd _).symm.trans (p g),hp⟩

end

end PicardModule

namespace PicardModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (max z u)} [Group G] (ρ : G →* BraidedAutEquivClass k C)
    (nd : IsMugerNondegenerate C)

/-- A prescribed action on components lifts to the Picard groupoid precisely
when its third obstruction vanishes. -/
theorem exists_monoidalLift_iff :
    letI := monoidal k C nd
    (∃ (F : Discrete G ⥤ PicardModule k C) (_ : F.Monoidal),
      ∀ g, PicardClasses.nondegenerateBoundaryIso k C nd (F.obj (Discrete.mk g)).cls = ρ g) ↔
      invertibleObstruction₃.{z,u} ρ nd = 0 := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  rw [invertibleObstruction₃_eq_zero_iff_lift.{z,u}]
  constructor
  · rintro ⟨F,_,h⟩
    exact ⟨BraidedAut.toLift _ (boundary_lift_cls (F := F) (ρ := ρ) nd h)⟩
  · rintro ⟨L⟩
    obtain ⟨F,m,h,_⟩ := exists_liftClass nd (Quotient.mk (Lift.isomorphism ρ) L)
    exact ⟨F,m,h⟩

end PicardModule

end CatLib
