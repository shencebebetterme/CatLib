/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:44:14 +08:00
-/
module

import CatLib.FusionCategory.SuperWitt.UnitaryReduction
import CatLib.FusionCategory.SuperWitt.UnitaryProduct
import CatLib.FusionCategory.Signature.Product

/-! # Unitarizability, condensation and common centers -/

open CatLib CategoryTheory MonoidalCategory CondensableAlgebraClass GradedHilbert
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

section
variable {C D : Type*} [Category.{0} C] [Category.{0} D] [FusionCategory ℂ C] [FusionCategory ℂ D]

example (e : HaveEquivalentCenters ℂ C D) (u : Nonempty (UnitaryModel C)) :
    Nonempty (UnitaryModel D) :=
  e.unitaryModel_iff.mp u

example [BraidedCategory C] (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    (p : TensorFunctor.UnitCrossing F) (dom : IsDominant F) (u : Nonempty (UnitaryModel C)) :
    IsPseudoUnitary D :=
  (p.unitaryModel dom u).some.pseudoUnitary

example [BraidedCategory C] {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (u : Nonempty (UnitaryModel C)) :
    letI := h.1.1
    Nonempty (UnitaryModel (RightModules A)) ∧ Nonempty (UnitaryModel (LocalModules A)) :=
  ⟨RightModules.unitaryModel h u,LocalModules.unitaryModel h u⟩

end

section
variable (X Y : NondegenerateBraidedFusion ℂ)
    {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A) (m : IsMax (of h))

include m in
example (e : X.wittClass = Y.wittClass) (u : Nonempty (UnitaryModel Y.C)) :
    Nonempty (UnitaryModel (X.localModel h).C) :=
  (X.wittClass_mem_unitarizable_iff_local h m).mp (e.symm ▸ Y.wittClass_mem_unitarizable u)

include m in
example (u : X.wittClass ∈ Witt.unitarizableSubgroup) :
    IsPseudoUnitary (X.localModel h).C :=
  (X.wittClass_mem_unitary_iff_local h m).mp (Witt.unitarizableSubgroup_le u)

end

section
open CatLib.SuperWitt

variable (X Y : Model ℂ) {A : X.C} [MonObj A] {B : Y.C} [MonObj B]
    (h : IsConnectedEtaleAlgebraObject ℂ A) (g : IsConnectedEtaleAlgebraObject ℂ B)
    (m : IsMax (of h)) (n : IsMax (of g))

include m n in
example (u : Nonempty (UnitaryModel X.C)) (v : Nonempty (UnitaryModel Y.C)) :
    letI := h.1.1
    letI := g.1.1
    Nonempty (LinearBraidedEquivalence ℂ (LocalModules A) (LocalModules B)) ↔
      ∃ (D : Type 1) (_ : Category.{0} D) (_ : UFC D) (T : Over ℂ D),
        Nonempty (Product X Y.reverse T.center) :=
  (class_eq_iff_local X Y h g m n).symm.trans (class_eq_iff_unitary_commonRelativeCenter u v)

include m in
example (x : WittGroup ℂ) (e : baseChange ℂ x = classOf X) :
    letI := h.1.1
    Nonempty (UnitaryModel (LocalModules A)) ↔ x ∈ Witt.unitarizableSubgroup :=
  (mem_unitarizable_iff_local X h m).symm.trans (by rw [← e,baseChange_mem_unitarizable_iff])

end
