/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:47:34 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryLattice
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Transport of fusion subcategories

A linear tensor equivalence preserves the unit and tensor multiplicities.
The induced order isomorphism is inverse image on arbitrary objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Pullback gives an order isomorphism Sub(D) ≃o Sub(C), sending S to
the full subcategory on the X with E(X) ∈ S. -/
def comapEquivalence : ClosedSimpleClasses k D ≃o ClosedSimpleClasses k C := by
  let e := SimpleClass.equivOfEquivalence E
  have unit : e (fusionUnitClass k) = fusionUnitClass k := by
    let iso := SimpleClass.mapRepIso E.functor (fusionUnitClass k) ≪≫
      E.functor.mapIso (fusionUnitClassRepIso k) ≪≫ (Functor.Monoidal.εIso E.functor).symm ≪≫
      (fusionUnitClassRepIso k).symm
    change SimpleClass.mapEquivalence E.functor (fusionUnitClass k) = _
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨iso⟩
  have mul (i j l : SimpleClass C) :
      fusionMultiplicity k (e i).rep (e j).rep (e l).rep =
        fusionMultiplicity k i.rep j.rep l.rep :=
    (fusionMultiplicity_congr k (SimpleClass.mapRepIso E.functor i)
      (SimpleClass.mapRepIso E.functor j) (SimpleClass.mapRepIso E.functor l)).trans
      (fusionMultiplicity_map k E.functor _ _ _)
  let pull (S : ClosedSimpleClasses k D) :=
    ofTensorClosed k (fun i => S.mem (e i)) (unit.symm ▸ S.unit)
      (fun i j l hi hj nz => S.mul _ _ _ hi hj ((mul i j l).symm ▸ nz))
  let push (T : ClosedSimpleClasses k C) :=
    ofTensorClosed k (fun j => T.mem (e.symm j)) (by rw [← unit, e.symm_apply_apply]; exact T.unit)
      (by
        intro i j l hi hj nz
        apply T.mul _ _ _ hi hj
        rwa [← mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨⟨pull, push, ?_, ?_⟩, ?_⟩
  · intro S
    apply SetLike.ext
    intro i
    change S.mem (e (e.symm i)) ↔ S.mem i
    rw [e.apply_symm_apply]
  · intro T
    apply SetLike.ext
    intro i
    change T.mem (e.symm (e i)) ↔ T.mem i
    rw [e.symm_apply_apply]
  · intro S T
    constructor
    · intro le j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      exact @le i hj
    · exact fun le i hi => @le (e i) hi

/-- A possibly reducible X lies in E⁻¹(S) iff E(X) lies in S. -/
theorem comapEquivalence_property (S : ClosedSimpleClasses k D) (X : C) :
    (comapEquivalence k E S).property X ↔ S.property (E.functor.obj X) := by
  let e := SimpleClass.equivOfEquivalence E
  have occurs (i : SimpleClass C) :
      (∃ f : (e i).rep ⟶ E.functor.obj X, f ≠ 0) ↔ (∃ f : i.rep ⟶ X, f ≠ 0) := by
    let iso : (e i).rep ≅ E.functor.obj i.rep := SimpleClass.mapRepIso E.functor i
    constructor
    · rintro ⟨f,hf⟩
      obtain ⟨g,hg⟩ := E.functor.map_surjective (iso.inv ≫ f)
      exact ⟨g,fun hz => hf ((cancel_epi iso.inv).mp (by rw [← hg,hz,Functor.map_zero,comp_zero]))⟩
    · rintro ⟨f,hf⟩
      exact ⟨iso.hom ≫ E.functor.map f, fun hz =>
        hf (E.functor.map_eq_zero_iff.mp ((cancel_epi iso.hom).mp (by rw [hz,comp_zero])))⟩
  constructor
  · intro hx j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact hx i ((occurs i).mp hj)
  · exact fun hx i hi => hx (e i) ((occurs i).mpr hi)

end CatLib.ClosedSimpleClasses
