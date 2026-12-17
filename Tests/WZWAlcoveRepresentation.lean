/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:44:24 +08:00
-/
import CatLib.Modular.WZW.AlcoveRepresentation

/-! # Full faithfulness, subquotients, direct sums, and ungraded simplicity -/

open CatLib CatLib.WZW CategoryTheory Limits QuantumGroup QuantumGroup.Lusztig

section
variable {K ι : Type} [Field K] {D : Datum K ι} {X Y : WeightModule D}
  (hx : X.HasIntegralWeights) (hy : Y.HasIntegralWeights)

include hx hy in
example (f : X.obj ⟶ Y.obj) : X.p.Preserves Y.p f := hx.preserves hy f

include hx hy in
example : (X ⊞ Y).HasIntegralWeights := hx.biprod hy

include hx in
example (S : Subobject X) :
    (S : WeightModule D).HasIntegralWeights ∧ (cokernel S.arrow).HasIntegralWeights :=
  ⟨hx.subobject S, hx.quotient S⟩

include hx in
example [Simple X] : Simple X.obj := hx.simple_obj
end

section
variable {t : DynkinType} {k : ℕ} (a b : Weight t k)

example : Simple a.alcoveModule.obj := inferInstance

example (h : a ≠ b) (f : a.alcoveModule.obj ⟶ b.alcoveModule.obj) : f = 0 :=
  a.alcoveRepresentation_hom_eq_zero h f

example : Nonempty (Weight t k ↪ SimpleClass (t.Representations k)) :=
  ⟨Weight.alcoveRepresentationClasses t k⟩

example (z : Weight (.A 1) k) : Simple z.alcoveModule.obj := inferInstance
example (z : Weight .E₈ k) : Simple z.alcoveModule.obj := inferInstance
example (z : Weight .G₂ k) : Simple z.alcoveModule.obj := inferInstance
end

#print axioms WeightModule.HasIntegralWeights.homEquiv
#print axioms WeightModule.HasIntegralWeights.projector
#print axioms WeightModule.HasIntegralWeights.limit
#print axioms WeightModule.HasIntegralWeights.colimit
#print axioms WeightModule.HasIntegralWeights.simple_obj
#print axioms Weight.simple_alcoveRepresentation
#print axioms Weight.alcoveRepresentationClasses
