/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:28:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CliffordTheory
public import CatLib.TensorCategory.Module.InductionSlices

/-! # The module equivalence of Clifford theory

The subgroup is the stabilizer of the module equivalence class. The
universal product furnished by the action compares by a module equivalence
with any other realization carrying the induced outer action.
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
variable {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)
attribute [local instance] SubcategoryAction.left SubcategoryAction.right ClosedSimpleClasses.fusionCategory
set_option maxHeartbeats 1400000
variable (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) (H : Subgroup G)
    (i : SimpleClass M) (le : γ.inertia ss i ≤ H)

local notation "D" => ClosedSimpleClasses.property (subgroupLabels γ H)
local notation "A" => ClosedSimpleClasses.Category (subgroupLabels γ H)
local notation "P" => simpleSupport (simpleActionOrbit (A) i)

/-- Left multiplication on the induced module is the original `C`-action,
with the module associator providing its compatibility with induction. -/
def cliffordSlices :
    let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
    letI := γ.blockAction ss H i
    (γ.cliffordInduction.{v,u} ss H i irr le).tensor.obj.LeftSlices C := by
  let := γ.subgroupLinear (M := M) H
  exact SubcategoryAction.inductionSlices (D) (P)
    ((simpleActionOrbit.stable (C := A) ss i).action_closed ss)

section
variable [∀ j : SimpleClass M, Projective j.rep]
variable {Z : Type u} [Category.{v} Z] [Abelian Z] [Linear k Z] [MonoidalLeftAction C Z]
    [LinearModuleCategory C Z k]

/-- The comparison to any model of the relative product preserves the
left action and is induced by the given action on pairs. -/
def cliffordComparison :
    letI := γ.blockAction ss H i
    ∀ T : RelativeDeligneTensorProduct.{v,u} (C := A) (M := C) (N := γ.subgroupBlock H i) («P» := Z) k,
      T.tensor.obj.LeftSlices C → ModuleEquivalence C M Z := by
  letI := γ.blockAction ss H i
  intro T b
  let R := γ.cliffordInduction.{v,u} ss H i irr le
  let e := R.comparison T
  let h : rightExactLinear k M Z e.functor := ⟨inferInstanceAs (PreservesFiniteColimits e.functor), inferInstance⟩
  have rex (X : C) : rightExactLinear k M M (actionLeft M X) := by
    let (m : M) : Projective m := projective_of_semisimple ss m
    exact ⟨(exact_of_all_projective _).2, inferInstance⟩
  have rex' (X : C) : rightExactLinear k Z Z (actionLeft Z X) := by
    let := (actionDualAdjunction Z (ᘁX : C) X).isLeftAdjoint
    exact ⟨inferInstanceAs (PreservesFiniteColimits (actionLeft Z X)), inferInstance⟩
  let l := ((γ.cliffordSlices ss irr H i le).exists_pair_left b e.functor h
    (R.comparisonTensorIso T) rex rex').choose
  exact { toFunctor := e.functor, linear := l, isEquivalence := e.isEquivalence_functor }

end

variable [FiniteAbelianCategory k M] (hf : γ.IsFaithful)

include irr in
/-- Galindo's choice of subgroup. The two conclusions are indecomposability
over the stabilizer and induction back to the original category. -/
theorem clifford :
    let H₀ := γ.classStabilizer ss hf i
    let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
    letI := γ.blockAction ss H₀ i
    IsIndecomposableSemisimpleAction (C := (γ.subgroupLabels H₀).Category) (M := γ.subgroupBlock H₀ i) ∧
      ∃ T : RelativeDeligneTensorProduct.{v,u} (C := (γ.subgroupLabels H₀).Category)
          (M := C) (N := γ.subgroupBlock H₀ i) («P» := M) k,
        Nonempty (T.tensor.obj.LeftSlices C) ∧
        ∀ X n, T.tensor.obj.toFunctor.obj (X,n) = X ⊙ₗ n.obj := by
  let H₀ := γ.classStabilizer ss hf i
  let (j : SimpleClass M) : Projective j.rep := projective_of_semisimple ss _
  let := γ.blockAction ss H₀ i
  exact ⟨γ.block_indecomposable ss H₀ i, γ.cliffordInduction ss H₀ i irr (γ.inertia_le ss hf i),
    ⟨γ.cliffordSlices ss irr H₀ i (γ.inertia_le ss hf i)⟩, fun _ _ => rfl⟩

end CatLib.FusionGrading

namespace CatLib.simpleActionOrbit
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] (ss : ∀ m : M, IsFiniteSemisimple m)

include ss in
theorem subset_of_mem {S : Set (SimpleClass M)} (h : IsStableSimpleSupport (C := C) S)
    {i : SimpleClass M} (hi : i ∈ S) : simpleActionOrbit C i ⊆ S := by
  rintro j ⟨X,f,hf⟩
  let := (ss _).isSplitEpi f
  exact h.of_nonzero ss hi X (section_ f) (fun z =>
    id_nonzero j.rep ((IsSplitEpi.id f).symm.trans (by rw [z, zero_comp])))

include ss in
/-- A simple submodule support is precisely a single orbit. -/
theorem minimal_iff [RightRigidCategory C] [∀ X : C, (actionLeft M X).Additive]
    (S : Set (SimpleClass M)) :
    Minimal (fun T => Set.Nonempty T ∧ IsStableSimpleSupport (C := C) T) S ↔
      ∃ i, S = simpleActionOrbit C i := by
  constructor
  · rintro ⟨⟨⟨i,hi⟩,h⟩,min⟩
    have sub := subset_of_mem ss h hi
    exact ⟨i, le_antisymm (min ⟨⟨i,refl i⟩,stable ss i⟩ sub) sub⟩
  · rintro ⟨i,rfl⟩
    refine ⟨⟨⟨i,refl i⟩,stable ss i⟩, ?_⟩
    rintro T ⟨⟨j,hj⟩,h⟩ sub
    exact subset_of_mem ss h (subset_of_mem ss h hj (symm ss (sub hj)))

end CatLib.simpleActionOrbit
