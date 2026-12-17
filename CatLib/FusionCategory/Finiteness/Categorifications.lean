/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:05:41 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorFiniteness
public import CatLib.FusionCategory.Rigidity.Recoupling

/-!
# Finiteness of categorifications of a fixed fusion ring

For a finite based ring `B` and an algebraically closed field `k` of characteristic
zero, there are only finitely many fusion categories with based ring `B`, up to
`k`-linear monoidal equivalence. The stronger marked version retains each
identification of a distinguished basis element with a simple isomorphism class.

The proof extracts a recoupling matrix at every vertex multiplicity, uses
`H³_DY(C) = 0` for the realized category to trivialize its dual-number
deformations, and applies the finite-component argument to the gauge orbits.
The representative family is chosen from the input, so unrecognized or
nonrigid solutions of the polynomial equations introduce no extra hypotheses.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorems 2.28
and 2.30, and §7.
-/

@[expose] public section
namespace CatLib.Categorification

open CategoryTheory
universe u

variable {I : Type} {R : Type*} [Ring R] {B : BasedRingData I R}
    {k : Type} [Field k]

/-- A fusion category admitting an identification `K₀(C) ≃ B`, without retaining a
choice of such an identification. -/
abbrev Realization (B : BasedRingData I R) (k : Type) [Field k] :=
  {X : FusionModel.{u,0,0} k // Nonempty (Categorification B k X.carrier)}

/-- Ordinary linear monoidal equivalence, allowing arbitrary permutations of simples. -/
def realizationSetoid (B : BasedRingData I R) (k : Type) [Field k] :
    Setoid (Realization.{u} B k) where
  r P Q := ∃ E : P.val.carrier ≌ Q.val.carrier,
    E.functor.Linear k ∧ Nonempty E.functor.Monoidal
  iseqv := by
    constructor
    · intro P
      exact ⟨CategoryTheory.Equivalence.refl,
        inferInstanceAs ((𝟭 P.val.carrier).Linear k), ⟨inferInstanceAs (𝟭 P.val.carrier).Monoidal⟩⟩
    · rintro P Q ⟨E, lin, ⟨mon⟩⟩
      let := E.inverseMonoidal
      exact ⟨E.symm, inferInstanceAs (E.inverse.Linear k), ⟨inferInstance⟩⟩
    · rintro P Q S ⟨E, lin, ⟨mon⟩⟩ ⟨F, lin', ⟨mon'⟩⟩
      exact ⟨E.trans F, inferInstanceAs ((E.functor ⋙ F.functor).Linear k), ⟨inferInstance⟩⟩

variable [IsAlgClosed k] [CharZero k]

/-- Every extracted pentagon is infinitesimally rigid. The fusion structure is
transported along the explicit reconstruction equivalence. -/
theorem infinitesimallyRigid [Fintype I] [DecidableEq I]
    {C : Type*} [Category.{0} C] [FusionCategory k C] (Q : Categorification B k C) :
    Q.associator.InfinitesimallyRigid := by
  let := rigidCategoryOfEquivalence Q.associatorEquivalence.toAdjunction
  exact Q.associator.infinitesimallyRigid_of_rigid

/-- Every family has finitely many representatives from the same family. Each
equivalence carries the simple labelled `i` to the simple labelled `i`. -/
theorem finite_family [Finite I] {J : Type*} {X : J → Type u}
    [∀ i, Category.{0} (X i)] [∀ i, FusionCategory k (X i)]
    (F : ∀ i, Categorification B k (X i)) :
    ∃ T : Finset J, ∀ i, ∃ j ∈ T, (F j).BasedEquivalent (F i) := by
  classical
  let := Fintype.ofFinite I
  exact finite_family_of_infinitesimallyRigid F fun i => (F i).infinitesimallyRigid

variable [Finite I]

/-- A finite collection of genuine fusion categories realizes every categorification
of `B`, up to linear tensor equivalence preserving the distinguished basis. -/
theorem finite_representatives (B : BasedRingData I R) (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ T : Finset (Model.{u} B k), ∀ {X : Type u} [Category.{0} X] [FusionCategory k X]
      (Q : Categorification B k X), ∃ P ∈ T, P.2.BasedEquivalent Q := by
  classical
  let := Fintype.ofFinite I
  exact finite_of_infinitesimallyRigid B k fun Q => Q.infinitesimallyRigid

/-- Ocneanu finiteness with marked simple objects. -/
theorem finite_based_classes (B : BasedRingData I R) (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (modelSetoid.{u} B k)) := by
  classical
  let := Fintype.ofFinite I
  exact finite_quotient_of_infinitesimallyRigid B k fun Q => Q.infinitesimallyRigid

/-- **Ocneanu finiteness**. For a fixed finite based ring `B`, the fusion categories
`C` with `K₀(C) ≃ B` have finitely many `k`-linear monoidal equivalence classes. -/
theorem finite_categorifications (B : BasedRingData I R) (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] :
    Finite (Quotient (realizationSetoid.{u} B k)) := by
  obtain ⟨T, cover⟩ := finite_representatives.{u} B k
  let forget : Model.{u} B k → Realization.{u} B k := fun P => ⟨P.1, ⟨P.2⟩⟩
  apply Finite.of_surjective (fun P : T => Quotient.mk (realizationSetoid B k) (forget P.val))
  intro z
  obtain ⟨X, rfl⟩ := Quotient.exists_rep z
  obtain ⟨Q⟩ := X.property
  obtain ⟨P, hP, E, lin, mon, _⟩ := cover Q
  exact ⟨⟨P, hP⟩, Quotient.sound ⟨E, lin, mon⟩⟩

end CatLib.Categorification
