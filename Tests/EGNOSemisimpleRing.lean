/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:07:47 +08:00
-/
import CatLib.TensorCategory.Semisimple.GrothendieckRing

/-! # EGNO 4.9.1, including the infinite-rank case -/

noncomputable section
open CategoryTheory CatLib CatLib.GrothendieckRing

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] (ss : ∀ X : C, IsFiniteSemisimple X)

include ss in
example [IsMultitensorCategory k C] :
    BasedRingData (SimpleClass C) (GrothendieckRing C) :=
  semisimpleBasedRingData k ss

example [IsTensorCategory k C] : (semisimpleBasedRingData k ss).IsUnital :=
  semisimpleBasedRingData_isUnital k ss

example [IsMultitensorCategory k C] [Finite (SimpleClass C)] :
    (semisimpleBasedRingData k ss).IsMultifusion :=
  semisimpleBasedRingData_isMultifusion k ss

example [IsTensorCategory k C] [Finite (SimpleClass C)] :
    (semisimpleBasedRingData k ss).IsFusion :=
  semisimpleBasedRingData_isFusion k ss

#print axioms GrothendieckRing.coordinates_hom
#print axioms GrothendieckRing.tau_of
#print axioms GrothendieckRing.dualHom
#print axioms GrothendieckRing.dualHom_involutive
#print axioms GrothendieckRing.tau_mul_simple
#print axioms GrothendieckRing.semisimpleBasedRingData
#print axioms GrothendieckRing.semisimpleBasedRingData_isUnital
#print axioms GrothendieckRing.semisimpleBasedRingData_isMultifusion
#print axioms GrothendieckRing.semisimpleBasedRingData_isFusion
