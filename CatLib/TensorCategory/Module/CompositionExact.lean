/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:44:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.CompositionAdjunction

/-! # Biexact composition and rigidity of module endofunctors

EGNO 7.11.3–4 and 7.12.1. In a finite exact module category, both adjoints
of a module functor again belong to the right-exact module functor category.
The two whiskering adjunctions imply preservation of all existing limits
and colimits in each variable of composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightExactModuleFunctor
open CategoryTheory MonoidalCategory Limits
open ModuleAdjunction
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C M N P : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [EnoughProjectives C]
  [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]
  [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]

section Adjoints
variable [FiniteAbelianCategory k M] (F : RightExactModuleFunctor C M N k)

/-- A right adjoint of `F`, with its strong module structure. Exactness of
the target module category makes this adjoint right exact. -/
def rightAdjointData (exactN : IsExactModuleAction C N) :
    Σ G : RightExactModuleFunctor C N M k, AdjunctionData F G := by
  let T := F.obj.toFunctor
  letI : T.Linear k := F.property.2
  letI : PreservesFiniteColimits T := F.property.1
  letI : T.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  letI : T.IsLeftAdjoint := FiniteRightAdjoint.isLeftAdjoint k T
  let a := Adjunction.ofIsLeftAdjoint T
  let U := T.rightAdjoint
  letI : U.IsRightAdjoint := a.isRightAdjoint
  letI : U.Additive := Functor.additive_of_preserves_binary_products _
  letI : T.LeftLinear C := F.obj.linear
  letI : U.LeftLinear C := rightAdjointLinear (C := C) a
  have ex := (Functor.exact_tfae U).out 1 4 |>.mp (additive_moduleFunctor_exact k exactN U)
  exact ⟨⟨{ toFunctor := U, linear := inferInstance }, ex.2, rightAdjoint_kLinear k a⟩,
    a, lineator_counit a⟩

/-- A left adjoint of `F`, with its strong module structure. Exactness of
the source gives the extra left exactness of `F` needed for existence. -/
def leftAdjointData (exactM : IsExactModuleAction C M) :
    Σ G : RightExactModuleFunctor C N M k, AdjunctionData G F := by
  let T := F.obj.toFunctor
  letI : T.Linear k := F.property.2
  letI : T.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  letI : T.IsRightAdjoint := (moduleFunctor_hasAdjoints k exactM F.obj).1
  let a := Adjunction.ofIsRightAdjoint T
  let U := T.leftAdjoint
  letI : U.IsLeftAdjoint := a.isLeftAdjoint
  letI : T.LeftLinear C := F.obj.linear
  letI : U.LeftLinear C := leftAdjointLinear (C := C) a
  exact ⟨⟨{ toFunctor := U, linear := inferInstance },
      inferInstanceAs (PreservesFiniteColimits U), leftAdjoint_kLinear k a⟩,
    a, fun X => (mate_iff a X).mp (unit_colineator a X)⟩

variable (P)

/-- Both adjoints of precomposition are themselves precomposition functors. -/
theorem precompose_hasAdjoints (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N) :
    (precompose P F).IsRightAdjoint ∧ (precompose P F).IsLeftAdjoint :=
  ⟨((rightAdjointData F exactN).2.precomposeAdjunction P).isRightAdjoint,
    ((leftAdjointData F exactM).2.precomposeAdjunction P).isLeftAdjoint⟩

/-- Both adjoints of postcomposition are postcomposition functors. -/
theorem postcompose_hasAdjoints (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N) :
    (postcompose P F).IsRightAdjoint ∧ (postcompose P F).IsLeftAdjoint :=
  ⟨((leftAdjointData F exactM).2.postcomposeAdjunction P).isRightAdjoint,
    ((rightAdjointData F exactN).2.postcomposeAdjunction P).isLeftAdjoint⟩

/-- Fixing the inner functor preserves finite limits and colimits of
right-exact module functors. -/
theorem precompose_exact (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N) :
    PreservesFiniteLimits (precompose P F) ∧ PreservesFiniteColimits (precompose P F) := by
  obtain ⟨_, _⟩ := precompose_hasAdjoints P F exactM exactN
  exact ⟨inferInstance, inferInstance⟩

/-- Fixing the outer functor gives the other exactness assertion. -/
theorem postcompose_exact (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N) :
    PreservesFiniteLimits (postcompose P F) ∧ PreservesFiniteColimits (postcompose P F) := by
  obtain ⟨_, _⟩ := postcompose_hasAdjoints P F exactM exactN
  exact ⟨inferInstance, inferInstance⟩

end Adjoints

variable (k) [FiniteAbelianCategory k M]

/-- EGNO 7.11.3. The actual composition bifunctor is exact in both
arguments. Finiteness is needed only for the first two module categories. -/
theorem composition_biexact [LinearModuleCategory C P k] [FiniteAbelianCategory k N]
    (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (exactP : IsExactModuleAction C P) :
    (∀ F : RightExactModuleFunctor C N P k,
      PreservesFiniteLimits ((composition k C M N P).obj F) ∧
      PreservesFiniteColimits ((composition k C M N P).obj F)) ∧
    (∀ G : RightExactModuleFunctor C M N k,
      PreservesFiniteLimits ((composition k C M N P).flip.obj G) ∧
      PreservesFiniteColimits ((composition k C M N P).flip.obj G)) :=
  ⟨fun F => postcompose_exact M F exactN exactP, fun G => precompose_exact P G exactM exactN⟩

/-- EGNO 7.12.1. Duals of module endofunctors in diagrammatic tensor order
are the right and left module adjoints just constructed. -/
@[instance_reducible] def rigid (exactM : IsExactModuleAction C M) :
    RigidCategory (RightExactModuleFunctor C M M k) where
  rightDual F := by
    let d := rightAdjointData F exactM
    letI := ModuleAdjunction.exactPairing (P := F.obj) (Q := d.1.obj) d.2.adj d.2.mate
    exact { rightDual := d.1
            exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (rightExactModuleFunctor C M M k).ι
              _ _ _ F d.1 (inferInstanceAs (ExactPairing F.obj d.1.obj)) }
  leftDual F := by
    let d := leftAdjointData F exactM
    letI := ModuleAdjunction.exactPairing (P := d.1.obj) (Q := F.obj) d.2.adj d.2.mate
    exact { leftDual := d.1
            exact := @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (rightExactModuleFunctor C M M k).ι
              _ _ _ d.1 F (inferInstanceAs (ExactPairing d.1.obj F.obj)) }

/-- Rigidity in EGNO's order of tensor product, ordinary composition. -/
@[instance_reducible] def dualRigid (exactM : IsExactModuleAction C M) :
    RigidCategory (DualModuleCategory C M k) := by
  letI := rigid k exactM
  infer_instance

end CatLib.RightExactModuleFunctor
