/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:30:52 +08:00
-/
import CatLib.TensorCategory.Deequivariantization.RecoveryFusion

/-! # Client for the canonical action on the recovered tensor category -/

open CategoryTheory CatLib CatLib.EquivariantObject CatLib.CategoricalGroupAction
open scoped CatLib.CentralMonObj

noncomputable section

variable (G C : Type*) [Group G] [Finite G] [Category* C] [CategoricalGroupAction G C]

section
variable [MonoidalCategory C] [MonoidalGroupAction G C] [Abelian C]

example (g h : G) :
    ((regularRightTranslation G C g).asHom.hom).hom ≫ regularEval C h = regularEval C (h*g) :=
  regularTranslate_eval C g h

variable [RigidCategory C]

example :
    letI := regularModuleAction G C
    ModuleEquivalence (Discrete G) C (RightModules (regularAlgebra G C).X) :=
  recoveryEquivariant G C

example (g : G) :
    letI := regularModuleAction G C
    (recovery G C).functor ⋙ act (RightModules (regularAlgebra G C).X) g ≅
      act C g ⋙ (recovery G C).functor :=
  recoveryActionIso C g

variable [MonoidalPreadditive C]

example (g : G) :
    letI := regularModuleAction G C
    letI := regularModuleMonoidalAction G C
    letI := recoveryLeftLinear G C
    (lineatorIso (recovery G C).functor g).hom.IsMonoidal :=
  recovery_equivariant_monoidal G C g

end

variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]

example : FusionCategory k (RightModules (regularAlgebra G C).X) :=
  regularModulesFusion k G C

example :
    letI := regularModuleAction G C
    TensorGroupAction k G (RightModules (regularAlgebra G C).X) :=
  regularModuleTensorAction G C k

example : (recovery G C).functor.Linear k := inferInstance

#print axioms CatLib.EquivariantObject.inductionShift_isIso
#print axioms CatLib.EquivariantObject.inductionShift_mul
#print axioms CatLib.EquivariantObject.inductionShift_tensor
#print axioms CatLib.EquivariantObject.regularTranslate_eval
#print axioms CatLib.EquivariantObject.regularRightTranslation
#print axioms CatLib.EquivariantObject.regularRightTranslation_central
#print axioms CatLib.EquivariantObject.recoveryShift
#print axioms CatLib.EquivariantObject.recoveryEquivariant
#print axioms CatLib.EquivariantObject.recovery_lineator
#print axioms CatLib.EquivariantObject.recovery_equivariant_monoidal
#print axioms CatLib.EquivariantObject.regularModuleTensorAction
#print axioms CatLib.EquivariantObject.recovery_linear
#print axioms CatLib.EquivariantObject.regularModulesFusion
#print axioms CatLib.EquivariantObject.fpDim_recovery
#print axioms CatLib.EquivariantObject.regularModules_globalFPDim
#print axioms CatLib.EquivariantObject.regularModules_globalFPDim_div
