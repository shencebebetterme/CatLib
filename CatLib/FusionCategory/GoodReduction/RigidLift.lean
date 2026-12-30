/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:51 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.LiftExistence
public import CatLib.FusionCategory.GoodReduction.LiftUniqueness
public import CatLib.FusionCategory.FusionMultiplicity.RigidDescent

/-! # Rigid recouplings over a complete local ring

The vacuum coefficients of a lifted associator are units because their
residues are units. The two contractions agree integrally by the pentagon.
Every field fiber is therefore rigid, with the same labels and table.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.RigidForm
open CategoryTheory IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {R k : Type} [CommRing R] [IsLocalRing R]
    [Field k] (f : R →+* k) (surj : Function.Surjective f)
include surj

/-- Any lift of a rigid recoupling carries the same rigid data over the base. -/
theorem rigid_of_reduction (D : N.RigidForm k) (A : N.Recoupling R) (h : A.map f = D.data) :
    ∃ P : N.RigidForm R, P.data = A ∧ P.map f = D := by
  let := IsLocalHom.of_surjective f surj
  exact ⟨D.descend f A h, rfl, D.map_descend f A h⟩

variable [IsAlgClosed k] [IsAdicComplete (maximalIdeal R) R]

/-- Existence and uniqueness up to a change of vertex bases inducing the
identity on the special fiber. The lifted data include both snake equations. -/
theorem exists_unique_lift (D : N.RigidForm k) :
    letI := D.rigid
    ∀ (s : ∀ i : SimpleClass D.Space, i.rep ≅ (doubleDual D.Space).obj i.rep),
      categoricalDimOfIso k s ≠ 0 →
      ∃ P : N.RigidForm R, P.map f = D ∧
        ∀ Q : N.RigidForm R, Q.map f = D →
          ∃ u : N.VertexGauge R, mapGauge f u = 1 ∧ u • P.data = Q.data := by
  let := D.rigid
  intro s hd
  obtain ⟨A,hA⟩ := D.data.exists_lift_of_dimension_ne_zero f surj s hd
  obtain ⟨P,hP,hp⟩ := rigid_of_reduction f surj D A hA
  refine ⟨P,hp,?_⟩
  intro Q hQ
  exact D.data.unique_lift_of_dimension_ne_zero f surj s hd P.data Q.data
    (congrArg data hp) (congrArg data hQ)

end CatLib.FusionMultiplicity.Rules.RigidForm
