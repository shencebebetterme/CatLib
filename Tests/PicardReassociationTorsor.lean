/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:17:25 +08:00
-/
import CatLib.FusionCategory.Grading.PicardReassociationTorsor

/-! # Actual balanced associators and their scalar tensorators -/

open CategoryTheory CatLib PicardMultiplication
open PicardMultiplication.CoherentReassociation
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] {P : PicardMultiplication k G B} {a : P.Reassociation}
    (ha : P.CompatibleReassociation a) (b c : P.CoherentReassociation)

include ha in
example (j : G → G → G → kˣ) : P.CompatibleReassociation (P.scale a j) := ha.scale j

include ha in
example : ∃! j, P.scale a j = b.val := ha.existsUnique_scale b.property.1

example : Nonempty P.CoherentReassociation ↔ ha.hasDefect.obstruction₄ = 0 :=
  ha.nonempty_coherent_iff

include ha in
noncomputable example : (P.homogeneousGrading a).Correction ≃ P.CoherentReassociation :=
  ha.correctionEquiv

example : classOf b = classOf c ↔ ∃ q, P.TensoratorCommutes b.val c.val q :=
  classOf_eq_iff b c

example {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) (g h l : G) (i) :
    ((c.twist hz).val g h l).hom.app i = z g h l • (c.val g h l).hom.app i :=
  c.twist_app hz g h l i

example {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z) :
    letI := b.torsor
    hz.cohomologyClass +ᵥ classOf c = classOf (c.twist hz) := b.vadd_mk c hz

#print axioms PicardMultiplication.CompatibleReassociation.scale
#print axioms PicardMultiplication.CompatibleReassociation.correctionEquiv
#print axioms PicardMultiplication.CompatibleReassociation.nonempty_coherent_iff
#print axioms PicardMultiplication.CompatibleReassociation.correctionClassesEquiv
#print axioms PicardMultiplication.CoherentReassociation.classification
#print axioms PicardMultiplication.CoherentReassociation.torsor
#print axioms PicardMultiplication.CoherentReassociation.vadd_mk
#print axioms PicardMultiplication.CoherentReassociation.vsub_twist
#print axioms PicardMultiplication.CompatibleReassociation.coherentTorsor
