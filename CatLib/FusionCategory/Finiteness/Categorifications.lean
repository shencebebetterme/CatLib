/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:05:41 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorFiniteness
public import CatLib.FusionCategory.Rigidity.Recoupling
public import CatLib.FusionCategory.Finiteness.BasedClasses

/-!
# Finiteness of categorifications of a fixed fusion ring

For a finite based ring `B` and an algebraically closed field `k` of characteristic
zero, there are only finitely many fusion categories with based ring `B`, up to
`k`-linear monoidal equivalence. The stronger marked version retains each
identification of a distinguished basis element with a simple isomorphism class.

The small-category proof extracts a recoupling matrix at every vertex multiplicity, uses
`H³_DY(C) = 0` for the realized category to trivialize its dual-number
deformations, and applies the finite-component argument to the gauge orbits.
The representative family is chosen from the input, so unrecognized or
nonrigid solutions of the polynomial equations introduce no extra hypotheses.
For arbitrary universes we specialize the multifusion orbit theorem,
keeping track of the permutations of the distinguished basis.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorems 2.28
and 2.30, and §7.
-/

@[expose] public section
namespace CatLib.Categorification

open CategoryTheory
universe u v

section Small
variable {I : Type} {R : Type*} [Ring R] {B : BasedRingData I R}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Every extracted pentagon is infinitesimally rigid. The fusion structure is
transported along the explicit reconstruction equivalence. -/
theorem infinitesimallyRigid [Fintype I] [DecidableEq I]
    {C : Type*} [Category.{0} C] [FusionCategory k C] (Q : Categorification B k C) :
    Q.associator.InfinitesimallyRigid := by
  let := rigidCategoryOfEquivalence Q.associatorEquivalence.toAdjunction
  exact Q.associator.infinitesimallyRigid_of_rigid

end Small

variable {I R : Type*} [Ring R] {B : BasedRingData I R}
    {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

set_option linter.checkUnivs false in
/-- A fusion category admitting an identification `K₀(C) ≃ B`, without retaining a
choice of such an identification. -/
abbrev Realization (B : BasedRingData I R) (k : Type*) [Field k] :=
  {X : FusionModel.{u,v,_} k // Nonempty (Categorification B k X.carrier)}

/-- Ordinary linear monoidal equivalence, allowing arbitrary permutations of simples. -/
def realizationSetoid (B : BasedRingData I R) (k : Type*) [Field k] :
    Setoid (Realization.{u,v} B k) :=
  tensorFamilySetoid k (fun P : Realization B k => P.val.carrier)

/-- Every family has finitely many representatives from the same family. Each
equivalence carries the simple labelled `i` to the simple labelled `i`. -/
theorem finite_family {J : Type*} {X : J → Type u}
    [∀ i, Category.{v} (X i)] [∀ i, FusionCategory k (X i)]
    (F : ∀ i, Categorification B k (X i)) :
    ∃ T : Finset J, ∀ i, ∃ j ∈ T, (F j).BasedEquivalent (F i) :=
  finite_based_multifusion_family F

/-- A finite collection of genuine fusion categories realizes every categorification
of `B`, up to linear tensor equivalence preserving the distinguished basis. -/
theorem finite_representatives (B : BasedRingData I R) (k : Type*)
    [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ T : Finset (Model.{u,v} B k), ∀ {X : Type u} [Category.{v} X] [FusionCategory k X]
      (Q : Categorification B k X), ∃ P ∈ T, P.2.BasedEquivalent Q := by
  obtain ⟨T, h⟩ := finite_family (X := fun P : Model.{u,v} B k => P.1.carrier) fun P => P.2
  refine ⟨T, ?_⟩
  intro X _ _ Q
  exact h ⟨⟨X⟩, Q⟩

/-- Ocneanu finiteness with marked simple objects. -/
theorem finite_based_classes (B : BasedRingData I R) (k : Type*)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (modelSetoid.{u,v} B k)) :=
  (finite_quotient_iff_finite_representatives _).mpr
    (finite_family (X := fun P : Model.{u,v} B k => P.1.carrier) fun P => P.2)

/-- **Ocneanu finiteness**. For a fixed based ring `B`, the fusion categories
`C` with `K₀(C) ≃ B` have finitely many `k`-linear monoidal equivalence classes. -/
theorem finite_categorifications (B : BasedRingData I R) (k : Type*)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (realizationSetoid.{u,v} B k)) := by
  classical
  exact finite_multifusion_classes (C := fun P : Realization.{u,v} B k => P.val.carrier)
    fun P => P.property.some

end CatLib.Categorification
