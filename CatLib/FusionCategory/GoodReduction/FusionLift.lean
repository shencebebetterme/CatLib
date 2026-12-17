/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:56:07 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.RigidLift
public import CatLib.FusionCategory.GoodReduction.Existence
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence

/-! # EGNO 9.16.1 for fusion categories of nonzero dimension

Present the category on finitely many labels with arbitrary multiplicity
spaces. Lift both associator matrices and the two rigid contractions over
the prescribed complete local ring. The special fiber is linearly tensor
equivalent to the given category. Each field fiber has the same fusion
rules, and lifts in the fixed presentation are unique up to an integral
gauge reducing to the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory IsLocalRing FusionCenter FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    (f : R →+* k) (surj : Function.Surjective f)
include surj

/-- Any rigid presentation admits a lift, unique with the prescribed
identification of the special fiber up to integral change of bases. -/
theorem RecouplingPresentation.exists_unique_lift (P : RecouplingPresentation k C)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0) :
    ∃ A : P.rules.RigidForm R, A.map f = P.form ∧
      ∀ B : P.rules.RigidForm R, B.map f = P.form →
        ∃ u : P.rules.VertexGauge R, mapGauge f u = 1 ∧ u • A.data = B.data := by
  let := P.form.rigid
  let := P.form.fusion
  let := P.linear
  let := P.monoidal
  let := SimpleClass.fintype k P.form.Space
  let t := simpleDoubleDualIso (C := P.form.Space) k
  have ht := categoricalDimOfIso_equivalence (C := P.form.Space) (D := C) k t s P.equiv
  exact P.form.exists_unique_lift f surj t (ht.symm ▸ hd)

/-- An arbitrary fusion category of nonzero categorical dimension over an
algebraically closed residue field admits a rigid lift to the complete
local base, with uniqueness in the fixed recoupling presentation. -/
theorem FusionCategory.exists_unique_lift
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0) :
    ∃ (P : RecouplingPresentation k C) (A : P.rules.RigidForm R),
      A.map f = P.form ∧
      (∃ e : (A.map f).Space ≌ C, e.functor.Linear k ∧ Nonempty e.functor.Monoidal) ∧
      (∀ {K : Type} [Field K] (g : R →+* K),
        Nonempty (FusionCategory K (A.map g).Space) ∧
        ∀ {n : ℕ} (e : Fin n ≃ P.I),
          categoryTable k ((A.map f).data.numbering e) = categoryTable K ((A.map g).data.numbering e)) ∧
      ∀ B : P.rules.RigidForm R, B.map f = P.form →
        ∃ u : P.rules.VertexGauge R, mapGauge f u = 1 ∧ u • A.data = B.data := by
  let P := FusionCategory.recouplingPresentation k C
  obtain ⟨A,hA,hu⟩ := P.exists_unique_lift f surj s hd
  refine ⟨P,A,hA,?_,?_,hu⟩
  · rw [hA]
    exact ⟨P.equiv,P.linear,⟨P.monoidal⟩⟩
  · intro K _ g
    exact ⟨⟨(A.map g).fusion⟩,fun e => A.fiber_table f g e⟩

end CatLib
