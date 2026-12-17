/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:14:47 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SubgroupOrbits

/-! # Clifford induction for graded fusion categories

For any subgroup containing the stabilizer of a neutral component, the
action of `C` on the corresponding subgroup orbit is universal for the
relative Deligne product. This includes the inertia group as well as
the potentially larger stabilizer of the equivalence class.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe v u
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
open MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
variable {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)
attribute [local instance] SubcategoryAction.left ClosedSimpleClasses.fusionCategory
variable (H : Subgroup G)
local notation "D" => ClosedSimpleClasses.property (subgroupLabels γ H)
local notation "A" => ClosedSimpleClasses.Category (subgroupLabels γ H)
attribute [local instance] SubcategoryAction.right
open ModuleInternalHom
variable (i : SimpleClass M)
local notation "P" => simpleSupport (simpleActionOrbit (A) i)

/-- The sum of the translates of the neutral component by `H`. -/
abbrev subgroupBlock := simpleActionOrbit.Component (C := A) i

@[instance_reducible] def blockAction : MonoidalLeftAction (A) (γ.subgroupBlock H i) := by
  let := γ.subgroupLinear (M := M) H
  exact simpleActionOrbit.action (C := A) ss i

theorem block_indecomposable :
    let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
    letI := γ.blockAction ss H i
    IsIndecomposableSemisimpleAction (C := A) (M := γ.subgroupBlock H i) := by
  let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
  let := γ.subgroupLinear (M := M) H
  exact simpleActionOrbit.indecomposable (C := A) ss i

theorem block_linear [FiniteAbelianCategory k M] :
    let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
    letI := γ.blockAction ss H i
    LinearModuleCategory (A) (γ.subgroupBlock H i) k := by
  let := γ.subgroupLinear (M := M) H
  exact simpleActionOrbit.linearModuleCategory k (V := A) ss i

variable (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) (le : γ.inertia ss i ≤ H)

/-- The given `C`-module category realizes `C ⊠_{C_H} M_H` with the original
action functor, without choosing a new model of the induced category. -/
def cliffordInduction :
    let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
    letI := γ.blockAction ss H i
    RelativeDeligneTensorProduct.{v,u} (C := A) (M := C) (N := γ.subgroupBlock H i) («P» := M) k := by
  let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
  let (m : M) : Projective m := projective_of_semisimple ss m
  let (n : (P).FullSubcategory) : Projective n := projective_of_semisimple (simpleSupport.semisimple _ ss) n
  let := γ.subgroupLinear (M := M) H
  let closed := (simpleActionOrbit.stable (C := A) ss i).action_closed ss
  let w (n q : (P).FullSubcategory) := fusionWitness (C := C) k n.obj q.obj
  refine SubcategoryAction.induction (D) (P) closed w
    (fun n q => internalHom_mem ss le n.property q.property (w n q)) k ?_
  intro m
  let h := fusionWitness (C := C) k i.rep m
  let := epi_eval_of_simple ss irr i h
  exact ⟨_, ⟨i.rep, (simpleSupport.rep_iff _ i).mpr (simpleActionOrbit.refl i)⟩,
    ⟨⟨Projective.factorThru (𝟙 m) h.eval, h.eval, Projective.factorThru_comp ..⟩⟩⟩

@[simp] theorem cliffordInduction_obj (X : C) (n : γ.subgroupBlock H i) :
    let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
    letI := γ.blockAction ss H i
    ((γ.cliffordInduction.{v,u} ss H i irr le).tensor.obj.toFunctor.obj (X,n)) = X ⊙ₗ n.obj := rfl

end CatLib.FusionGrading
