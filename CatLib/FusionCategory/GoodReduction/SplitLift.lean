/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:03:55 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.SplitRigidLift
public import CatLib.FusionCategory.GoodReduction.SplitPresentation
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # EGNO 9.16.1 over arbitrary split ground fields

Let `f : R →+* k` present the field as the residue field of a complete
local ring. Lift any fixed rigid presentation. In particular this works
for the presentation obtained from a numbering of the simple classes
of the given category. Specializing to a field, including the fraction
field when the base is a domain, gives an actual fusion category with
the original multiplication table.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory IsLocalRing FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    (f : R →+* k) (surj : Function.Surjective f) (split : IsSplit k C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0)

section Table
omit [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]

/-- For every numbering, the multiplication table of the original category
equals that of the specified field fiber. -/
theorem RecouplingPresentation.table_of_lift (P : RecouplingPresentation k C)
    (A : P.rules.RigidForm R) (ha : A.map f = P.form)
    {K : Type} [Field K] (g : R →+* K) {n : ℕ} (e : Fin n ≃ P.I) :
    categoryTable k ((P.form.data.numbering e).trans (SimpleClass.equivOfEquivalence P.equiv)) =
    categoryTable K ((A.map g).data.numbering e) := by
  let := P.form.fusion
  let := P.linear
  let := P.monoidal
  let : P.equiv.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h := A.fiber_table f g e
  rw [ha] at h
  exact (categoryTable_of_equivalence (k := k) P.equiv (P.form.data.numbering e)).trans h

end Table

include surj split hd

/-- In any prescribed rigid presentation, uniqueness holds integrally,
by a gauge which reduces to the identity. -/
theorem RecouplingPresentation.exists_unique_lift_of_split (P : RecouplingPresentation k C) :
    ∃ A : P.rules.RigidForm R, A.map f = P.form ∧
      ∀ B : P.rules.RigidForm R, B.map f = P.form →
        ∃ u : P.rules.VertexGauge R, mapGauge f u = 1 ∧ u • A.data = B.data := by
  let := P.linear
  let := P.monoidal
  have h := P.form.dimension_equivalence split P.equiv s
  exact P.form.exists_unique_lift_of_dimension f surj (h.symm ▸ hd)

/-- A rigid lift and the comparison with the original split category.
All field fibers are unique up to linear tensor equivalence, independently
of any choice of a coefficient field in the base. -/
theorem FusionCategory.exists_unique_lift_of_split :
    ∃ (P : RecouplingPresentation k C) (A : P.rules.RigidForm R),
      A.map f = P.form ∧
      (∃ e : (A.map f).Space ≌ C, e.functor.Linear k ∧ Nonempty e.functor.Monoidal) ∧
      (∀ {K : Type} [Field K] (g : R →+* K),
        Nonempty (FusionCategory K (A.map g).Space) ∧ IsSplit K (A.map g).Space ∧
        ∀ {n : ℕ} (e : Fin n ≃ P.I),
          categoryTable k ((P.form.data.numbering e).trans (SimpleClass.equivOfEquivalence P.equiv)) =
          categoryTable K ((A.map g).data.numbering e)) ∧
      ∀ B : P.rules.RigidForm R, B.map f = P.form →
        (∃ u : P.rules.VertexGauge R, mapGauge f u = 1 ∧ u • A.data = B.data) ∧
        ∀ {K : Type} [Field K] (g : R →+* K),
          ∃ E : (A.map g).Space ≌ (B.map g).Space,
            E.functor.Linear K ∧ Nonempty E.functor.Monoidal := by
  let P := FusionCategory.splitRecouplingPresentation split s
  obtain ⟨A,hA,hu⟩ := P.exists_unique_lift_of_split f surj split s hd
  refine ⟨P,A,hA,?_,?_,?_⟩
  · rw [hA]
    exact ⟨P.equiv,P.linear,⟨P.monoidal⟩⟩
  · intro K _ g
    exact ⟨⟨(A.map g).fusion⟩,GradedVec.isSplit K P.I,fun e => P.table_of_lift f A hA g e⟩
  · intro B hB
    refine ⟨hu B hB,?_⟩
    intro K _ g
    obtain ⟨u,_,eq⟩ := hu B hB
    apply Recoupling.equivalent_of_mem_orbit
    change (B.data.map g) ∈ MulAction.orbit (P.rules.VertexGauge K) (A.data.map g)
    exact ⟨mapGauge g u,by rw [← eq,Recoupling.map_smul]⟩

end CatLib
