/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:44:31 +08:00
-/
module

public import CatLib.QuantumTopology.Fusion
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import Canon.Lemmas.TensorCat.SimpleClassDual

/-! # Unit, duality and tensor multiplicities under the simple-label equivalence -/

public section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

theorem labelUnit (C : Type*) [Category* C] [FusionCategory k C] :
    letI := isFusion k C
    labels C (fusionUnitClass k) = TensorCat.SimpleClass.unit k C := by
  let := isFusion k C
  let := TensorCat.IsFusion.simple_unit k C
  exact (TensorCat.SimpleClass.mk_eq_mk_iff _ _).mpr ⟨fusionUnitClassRepIso k⟩

theorem labelDual [IsAlgClosed k] (i : SimpleClass C) :
    letI := isFusion k C
    labels C (fusionDualClass k i) = TensorCat.SimpleClass.dual k (labels C i) := by
  let := isFusion k C
  let := simple_rightDual k i.rep
  refine Eq.trans ?_ (TensorCat.SimpleClass.dual_mk k i.rep (i.repᘁ : C)).symm
  exact (TensorCat.SimpleClass.mk_eq_mk_iff _ _).mpr ⟨SimpleClass.repOfIso (i.repᘁ : C)⟩

theorem fusionCoeff (i j a : SimpleClass C) :
    TensorCat.fusionCoeff k (labels C i).out (labels C j).out (labels C a).out =
      fusionMultiplicity k i.rep j.rep a.rep :=
  fusionMultiplicity_congr k (labelIso C i) (labelIso C j) (labelIso C a)

end CatLib.QuantumTopology
