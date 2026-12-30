/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:42:23 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.PositiveNormalization
public import CatLib.FusionCategory.Unitarity.TensorFunctors
public import CatLib.FusionCategory.Unitarity.Transformations

/-! # Canonical positive normalization of a tensor functor

A change of metric on the values of a tensor functor is determined by
unitarity. Two changes of metric differ by a monoidal comparison between
unitary functors, hence by a unitary isomorphism. Positivity removes that
freedom, even for functors which are not full.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Functor.Monoidal CStarCategory TensorCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
    [UnitaryFusionCategory C] [UnitaryFusionCategory D]
    {F G H : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear ℂ]

/-- Transports to unitary functors are related by a unitary comparison,
including when the transports give different constraints to one functor. -/
theorem unitary_comparison_transport (i : F ≅ G) (j : F ≅ H)
    (u : letI := transport i; IsUnitary G)
    (v : letI := transport j; IsUnitary H) (X : C) :
    IsUnitaryIso ((i.symm ≪≫ j).app X) := by
  let := transport i
  let := transport j
  let := Functor.additive_of_iso i
  let := Functor.linear_of_iso ℂ i
  let := natTransIsMonoidal_of_transport i
  let := natTransIsMonoidal_of_transport j
  let : (i.symm ≪≫ j).hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (i.inv ≫ j.hom))
  exact unitary_comparison u v (i.symm ≪≫ j) X

/-- A linear tensor functor has a unique positive unitarizing family. -/
theorem unique_positive_conjugation (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] :
    ∃! w : ∀ X, F.obj X ≅ F.obj X,
      (∀ X, Positive (w X).hom) ∧ IsUnitary (conjFunctor F w) := by
  obtain ⟨w,p,u⟩ := isUnitarizable_iff_conjugate.mp (unitary_model F)
  refine ⟨w,⟨p,u⟩,?_⟩
  rintro v ⟨q,t⟩
  funext X
  exact Positive.eq_of_unitary_quotient (q X) (p X)
    (unitary_comparison_transport (conjFunctorIso F v) (conjFunctorIso F w) t u X)

/-- For a dagger functor the canonical change is a natural automorphism.
Only the monoidal constraints have to be transported. -/
theorem unique_positive_normalization (h : PreservesDagger F) :
    ∃! p : F ≅ F, NatPositive p.hom ∧ (letI := transport p; IsUnitary F) := by
  obtain ⟨p,hp,u⟩ := (isUnitarizable_iff_positive h).mp (unitary_model F)
  refine ⟨p,⟨hp,u⟩,?_⟩
  rintro q ⟨hq,v⟩
  apply Iso.ext
  ext X
  exact congrArg Iso.hom (Positive.eq_of_unitary_quotient (e := q.app X) (f := p.app X)
    ((positive_iff _).mp hq X) ((positive_iff _).mp hp X)
    (unitary_comparison_transport q p v u X))

end CatLib.Unitary
