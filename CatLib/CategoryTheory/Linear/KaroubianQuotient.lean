/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:01:58 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.KaroubianRadical
public import CatLib.CategoryTheory.Linear.SurvivingIndecomposables

/-! # A semisimple trace quotient without an abelian source

Idempotents lift through the full projection. Each indecomposable in the
quotient comes from an indecomposable in the source. The trace test makes
all nonzero maps between such images invertible, giving semisimplicity
on the quotient itself without a smallness hypothesis on the simple labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {k C V : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
    [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)

theorem quotient_hom_finite [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] (X Y : t.Quot) :
    FiniteDimensional k (X ⟶ Y) :=
  FiniteDimensional.of_surjective (t.project.mapLinearMap k (X := X.as) (Y := Y.as))
    t.project.map_surjective

variable [IsIdempotentComplete C] [∀ X : C, FiniteDimensional k (X ⟶ X)]

omit [IsIdempotentComplete C] in
/-- Endomorphisms of any projected object form a finite-dimensional algebra. -/
theorem quotient_end_finite (X : t.Quot) : FiniteDimensional k (X ⟶ X) :=
  FiniteDimensional.of_surjective (t.project.mapLinearMap k (X := X.as) (Y := X.as))
    t.project.map_surjective

/-- Over a Hom-finite Karoubian source the projection creates splittings
of idempotents, for any cyclic trace. -/
theorem quotient_idempotentComplete : IsIdempotentComplete t.Quot := by
  constructor
  rintro ⟨X⟩ p hp
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  obtain ⟨q,hq,eq⟩ := lift_projector k t.project (X := X) p hp
  obtain ⟨Y,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split X q hq
  exact ⟨t.project.obj Y,t.project.map i,t.project.map r,
    by rw [← t.project.map_comp, ir, t.project.map_id],
    by rw [← t.project.map_comp, ri, eq]⟩

variable [HasFiniteBiproducts C] [IsAlgClosed k] (ht : t.KillsNilpotents)
include ht

/-- Schur's lemma in the trace quotient follows from the test upstairs
even before constructing the kernels and cokernels downstairs. -/
theorem quotient_schur : SchurOnIndecomposables t.Quot := by
  rintro ⟨X⟩ ⟨Y⟩ hx hy f ne
  obtain ⟨A,ia,⟨u⟩⟩ := indecomposable_image_lift k t.project (X := X) hx
  obtain ⟨B,ib,⟨v⟩⟩ := indecomposable_image_lift k t.project (X := Y) hy
  obtain ⟨g,hg⟩ := t.project.map_surjective (u.hom ≫ f ≫ v.inv)
  have e : f = u.inv ≫ t.project.map g ≫ v.hom := by rw [hg]; simp
  have ng : t.project.map g ≠ 0 := fun h => ne (by rw [e,h,zero_comp,comp_zero])
  have : IsIso g := by
    by_contra n
    exact ng ((t.map_zero_iff g).mpr ((t.mem_radical_karoubian ht ia ib g).mpr (.inr n)))
  rw [e]
  infer_instance

/-- The abelian structure on the actual quotient uses the original
addition and scalar multiplication of morphism classes. -/
@[instance_reducible] def karoubianAbelian (h : t.KillsNilpotents) : Abelian t.Quot := by
  let := t.quotient_idempotentComplete
  let := t.quotient_end_finite
  exact SchurOnIndecomposables.abelian k (t.quotient_schur h)

/-- Every object in the quotient is a finite biproduct of simples. -/
theorem karoubian_semisimple :
    letI := t.karoubianAbelian ht
    ∀ X : t.Quot, IsFiniteSemisimple X := by
  let := t.karoubianAbelian ht
  let := t.quotient_end_finite
  exact SchurOnIndecomposables.semisimple k (t.quotient_schur ht)

variable {X Y : C}

theorem isZero_project_karoubian (d : Indecomposable X) :
    IsZero (t.project.obj X) ↔ t.tr X (𝟙 X) = 0 := by
  rw [IsZero.iff_id_eq_zero, ← t.project.map_id, t.map_zero_iff, t.mem_radical_karoubian ht d d]
  simp [show IsIso (𝟙 X) by infer_instance]

theorem simple_project_karoubian (d : Indecomposable X) (nz : t.tr X (𝟙 X) ≠ 0) :
    Simple (t.project.obj X) := by
  let := t.karoubianAbelian ht
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  exact (image_simple_or_zero k t.project d (t.karoubian_semisimple ht _)).resolve_right
    (fun z => nz ((t.isZero_project_karoubian ht d).mp z))

/-- The simples are precisely the images of indecomposables with nonzero
identity trace. -/
theorem simple_iff_project (A : t.Quot) :
    Simple A ↔ ∃ X : C, Indecomposable X ∧ t.tr X (𝟙 X) ≠ 0 ∧ Nonempty (t.project.obj X ≅ A) := by
  constructor
  · intro s
    obtain ⟨X,d,⟨e⟩⟩ := indecomposable_image_lift k t.project (X := A.as) (indecomposable_of_simple A)
    exact ⟨X,d,fun z => id_nonzero A ((IsZero.iff_id_eq_zero A).mp
      (((t.isZero_project_karoubian ht d).mpr z).of_iso e.symm)),⟨e⟩⟩
  rintro ⟨X,d,nz,⟨e⟩⟩
  have := t.simple_project_karoubian ht d nz
  exact Simple.of_iso e.symm

/-- Projection distinguishes all surviving isomorphism classes. -/
theorem project_iso_karoubian (a : Indecomposable X) (b : Indecomposable Y)
    (nz : t.tr X (𝟙 X) ≠ 0) :
    Nonempty (t.project.obj X ≅ t.project.obj Y) ↔ Nonempty (X ≅ Y) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ⟨t.project.mapIso e⟩⟩
  let := t.karoubianAbelian ht
  have : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  have : FiniteDimensional k (End Y) := End.linearEquiv.symm.finiteDimensional
  exact iso_of_image_iso k t.project a b (fun z => nz ((t.isZero_project_karoubian ht a).mp z)) e

end CatLib.CyclicTrace
