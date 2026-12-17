/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:20:11 +08:00
-/
import CatLib.TensorCategory.Extension.CorrectionTorsor
import CatLib.FusionCategory.Grading.ScalarEquivalence

/-! # The action on associators and scalar monoidal equivalences -/

open CategoryTheory CatLib CatLib.TensorReassociation CatLib.TensorReassociation.GradedStructure
noncomputable section
namespace TestCorrectionTorsor
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)}
    [Category.{u} C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
    {D : A.GradedStructure k G} (j l r : D.Correction)

example : j.torsor = l.torsor := j.torsor_eq l

example {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    letI := j.torsor
    hz.cohomologyClass +ᵥ Quotient.mk (Correction.isomorphism D) l =
      Quotient.mk (Correction.isomorphism D) (l.twist hz) :=
  j.vadd_mk l hz

example :
    letI := j.torsor
    Quotient.mk (Correction.isomorphism D) r -ᵥ Quotient.mk (Correction.isomorphism D) l =
      ((l.hasDefect.correction_ratio_iff l.property r.val).mp r.property).cohomologyClass :=
  j.vsub_mk r l

example {ω : G → G → G → G → kˣ} (h : D.HasDefect ω) (vanish : h.obstruction₄ = 0)
    (x y : Correction.Classes D) :
    letI := h.correctionTorsor vanish
    ∃! ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3, ξ +ᵥ x = y := by
  let := h.correctionTorsor vanish
  exact ⟨y -ᵥ x, vsub_vadd _ _, fun ξ e => by rw [← e, vadd_vsub]⟩

variable {B : Type (u+1)} [Category.{u} B] [FusionCategory k B] (S : D.ExtensionData B)

/-- Equality in the quotient is detected by actual monoidal structures
on the identity functor with scalar tensorators. -/
theorem eq_iff_scalar_equivalence :
    Quotient.mk (Correction.isomorphism D) j = Quotient.mk (Correction.isomorphism D) l ↔
      Nonempty (S.ScalarEquivalence j l) := by
  rw [Correction.mk_eq_iff]
  exact ⟨fun ⟨q,e⟩ => ⟨S.scalarEquivalence j l q e⟩, fun ⟨e⟩ => ⟨e.q,e.intertwines⟩⟩

#print axioms IsAssociatorCocycle.cohomologyClass_mul
#print axioms Correction.hasDefect
#print axioms Correction.isomorphism
#print axioms Correction.classification
#print axioms Correction.torsor
#print axioms Correction.vadd_mk
#print axioms Correction.vsub_mk
#print axioms HasDefect.correctionTorsor
#print axioms eq_iff_scalar_equivalence

end TestCorrectionTorsor
