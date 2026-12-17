/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:28:38 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RecoveryAction
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.FusionCategory.Equivalence

/-!
# Fusion and dimension under regular de-equivariantization

For a tensor action of a finite group on a fusion category, the module
category `(Cᴳ)_{Ind 𝟙}` is fusion in any characteristic. Its tensor product
is the central balanced product and its morphisms have the original
linear structure. When `|G|` is invertible, its global dimension is the
global dimension of `Cᴳ` divided by `|G|`.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false

variable (k G C : Type*) [Field k] [Group G] [Category* C] [FusionCategory k C]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]

local notation "D" => RightModules (Mon.X (regularAlgebra G C))

section
variable [Finite G]

/-- Recovery gives a fusion category on the given relative tensor product
`M ⊗_(Ind 𝟙) N`, even if `Cᴳ` itself is not semisimple. -/
@[instance_reducible] def regularModulesFusion : FusionCategory k (D) := by
  let e := recovery G C
  let : e.symm.functor.Additive := e.inverse_additive
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  letI : e.symm.functor.Monoidal := e.inverseMonoidal
  exact FusionCategory.ofMonoidalEquivalence k e.symm

variable [IsAlgClosed k]

/-- De-equivariantizing the equivariantization restores `FPdim(C)`. -/
theorem regularModules_globalFPDim :
    letI := regularModulesFusion k G C
    letI := (regularModulesFusion k G C).rigid
    letI := (regularModulesFusion k G C).monoidalPreadditive
    letI := FusionCategory.toIsFusionCategory (s := regularModulesFusion k G C)
    fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k := by
  let := regularModulesFusion k G C
  let := (regularModulesFusion k G C).rigid
  let := (regularModulesFusion k G C).monoidalPreadditive
  let := FusionCategory.toIsFusionCategory (s := regularModulesFusion k G C)
  exact (fusionGlobalFPDim_equivalence k (recovery G C)).symm

/-- For each object, the comparison preserves dimension in the recovered category. -/
theorem fpDim_recovery (X : C) :
    letI := regularModulesFusion k G C
    letI := (regularModulesFusion k G C).rigid
    letI := (regularModulesFusion k G C).monoidalPreadditive
    letI := FusionCategory.toIsFusionCategory (s := regularModulesFusion k G C)
    fusionFPDim k ((recovery G C).functor.obj X) = fusionFPDim k X := by
  let := regularModulesFusion k G C
  let := (regularModulesFusion k G C).rigid
  let := (regularModulesFusion k G C).monoidalPreadditive
  let := FusionCategory.toIsFusionCategory (s := regularModulesFusion k G C)
  exact fusionFPDim_map k (recovery G C).functor
    (fun A B => (Functor.Monoidal.μIso _ A B).symm) (Functor.Monoidal.εIso _).symm X

end

variable [Fintype G] [NeZero (Fintype.card G : k)] [IsAlgClosed k]

/-- The regular algebra has dimension `|G|`, so the dimension of its module
category is `FPdim(Cᴳ) / |G|`. -/
theorem regularModules_globalFPDim_div :
    letI := regularModulesFusion k G C
    letI := (regularModulesFusion k G C).rigid
    letI := (regularModulesFusion k G C).monoidalPreadditive
    letI := FusionCategory.toIsFusionCategory (s := regularModulesFusion k G C)
    fusionGlobalFPDim (C := D) k =
      fusionGlobalFPDim (C := EquivariantObject G C) k / Fintype.card G := by
  let := regularModulesFusion k G C
  let := (regularModulesFusion k G C).rigid
  let := (regularModulesFusion k G C).monoidalPreadditive
  let := FusionCategory.toIsFusionCategory (s := regularModulesFusion k G C)
  rw [regularModules_globalFPDim, globalFPDim, mul_div_cancel_left₀ _ (by positivity)]

end CatLib.EquivariantObject
