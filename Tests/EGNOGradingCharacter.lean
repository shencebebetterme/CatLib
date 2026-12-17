/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:53:26 +08:00
-/
import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! EGNO 4.14.3 at arbitrary simple rank. -/

open CategoryTheory MonoidalCategory CatLib CatLib.TensorIdentityAut
noncomputable section

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)

local notation "U" => semisimpleUniversalGradingGroup k C

include ss in
example : TensorIdentityAut C ≃* (U →* kˣ) := characterEquiv k ss

example (s t : TensorIdentityAut C) :
    characterEquiv k ss (s * t) = characterEquiv k ss s * characterEquiv k ss t :=
  map_mul _ _ _

example (s : TensorIdentityAut C) (i : SimpleClass C) :
    s.app i.rep = (characterEquiv k ss s ((semisimpleUniversalGrading k C).degree i) : k) •
      𝟙 i.rep :=
  characterEquiv_spec k ss s i

example (χ : U →* kˣ) : characterEquiv k ss (ofCharacter k ss χ) = χ :=
  (characterEquiv k ss).apply_symm_apply χ

#print axioms semisimpleUniversalGrading_lift
#print axioms GrothendieckRing.composition_coeff_ne_zero_iff
#print axioms semisimpleUniversalGrading_faithful
#print axioms simpleScalar_tensor
#print axioms character_degree
#print axioms isoOfCharacter_isMonoidal
#print axioms ofCharacter_app
#print axioms characterEquiv
#print axioms characterEquiv_spec
