/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:07:30 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.KaroubianQuotient
public import CatLib.CategoryTheory.Semisimple.TraceQuotient

/-! # Simple classes of a Karoubian trace quotient

Projection induces the bijection of Etingof–Ostrik, Theorem 2.6, without
restricting the size of the collection of surviving indecomposables.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {k C V : Type*} [Field k] [IsAlgClosed k] [Category* C] [Preadditive C]
    [Linear k C] [IsIdempotentComplete C] [HasFiniteBiproducts C]
    [∀ X : C, FiniteDimensional k (X ⟶ X)] [AddCommGroup V] [Module k V]
    (t : CyclicTrace k C V) (ht : t.KillsNilpotents)

/-- Send the class of a surviving indecomposable to its class in the quotient. -/
def karoubianClass (i : t.Label) : SimpleClass t.Quot :=
  have := t.simple_project_karoubian ht (t.survives_rep i).1 (t.survives_rep i).2
  SimpleClass.of (t.project.obj (t.rep i))

/-- All simple classes in the quotient arise uniquely in this way. -/
def karoubianSimpleEquiv : t.Label ≃ SimpleClass t.Quot :=
  Equiv.ofBijective (t.karoubianClass ht) (by
    constructor
    · intro i j h
      have := t.simple_project_karoubian ht (t.survives_rep i).1 (t.survives_rep i).2
      have := t.simple_project_karoubian ht (t.survives_rep j).1 (t.survives_rep j).2
      obtain ⟨e⟩ := (t.project_iso_karoubian ht (t.survives_rep i).1 (t.survives_rep j).1
        (t.survives_rep i).2).mp (SimpleClass.of_eq_iff.mp h)
      have eq := congr_toSkeleton_of_iso (ObjectProperty.isoMk t.survives
        (X := (fromSkeleton _).obj i) (Y := (fromSkeleton _).obj j) e)
      simpa only [toSkeleton_fromSkeleton_obj] using eq
    intro j
    obtain ⟨X,d,nz,⟨e⟩⟩ := (t.simple_iff_project ht j.rep).mp inferInstance
    let A : t.survives.FullSubcategory := ⟨X,d,nz⟩
    refine ⟨toSkeleton A, ?_⟩
    have u : t.rep (toSkeleton A) ≅ X := t.survives.ι.mapIso (fromSkeletonToSkeletonIso A)
    have := t.simple_project_karoubian ht (t.survives_rep (toSkeleton A)).1
      (t.survives_rep (toSkeleton A)).2
    exact (SimpleClass.of_eq_iff.mpr ⟨t.project.mapIso u ≪≫ e⟩).trans (SimpleClass.of_rep j))

/-- The representative of the corresponding class is the original image up to isomorphism. -/
def karoubianSimpleRepIso (i : t.Label) :
    (t.karoubianSimpleEquiv ht i).rep ≅ t.project.obj (t.rep i) :=
  have := t.simple_project_karoubian ht (t.survives_rep i).1 (t.survives_rep i).2
  SimpleClass.repOfIso (t.project.obj (t.rep i))

end CatLib.CyclicTrace
