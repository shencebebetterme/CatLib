/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:51:29 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.AdicRecoupling
public import CatLib.FusionCategory.GoodReduction.PentagonPrimitive
public import CatLib.FusionCategory.GoodReduction.PentagonCompatibility
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # EGNO 9.16.1, lifting the associator

The obstruction in each infinitesimal layer is a normalized four-cocycle.
Its primitive is supplied by categorical averaging. Complete the tower
using the algebra representing recouplings, so all equations, including
both inverse identities, hold over the original ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory IsLocalRing CatLib.FusionMultiplicity.PentagonCoordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [Field k] [IsAlgClosed k]

/-- Exactness in degree four expressed entirely in fusion channels. -/
theorem fourth_exact_of_dimension_ne_zero (D : N.Recoupling k) [RigidCategory D.Space]
    (s : ∀ i : SimpleClass D.Space, i.rep ≅ (doubleDual D.Space).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0) : PentagonCoordinates.Exact N D.F := by
  intro P h hc hz
  exact primitive D s hd h (closed D h hc) hz

/-- Over a complete local ring with algebraically closed residue field,
every rigid recoupling of nonzero categorical dimension lifts. -/
theorem exists_lift_of_dimension_ne_zero
    {R : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (f : R →+* k) (surj : Function.Surjective f)
    (D : N.Recoupling k) [RigidCategory D.Space]
    (s : ∀ i : SimpleClass D.Space, i.rep ≅ (doubleDual D.Space).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0) : ∃ A : N.Recoupling R, A.map f = D := by
  let := f.toAlgebra
  let x := Algebra.ofId R k
  let : IsAdicComplete (RingHom.ker x) R := by
    change IsAdicComplete (RingHom.ker f) R
    rw [ker_eq_maximalIdeal f surj]
    infer_instance
  exact adic_lift x surj D (normalized D) (D.fourth_exact_of_dimension_ne_zero s hd)

end CatLib.FusionMultiplicity.Rules.Recoupling
