/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 05:57:57 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.AlgebraModuleDual
public import CatLib.FusionCategory.Dimension.ReverseTensor
public import CatLib.FusionCategory.MoritaWitness
public import CatLib.TensorCategory.Module.MoritaTransport
public import CatLib.TensorCategory.Module.Reconstruction

/-! # FP dimensions from categorical Morita data

A Morita comparison identifies the reverse tensor of `D` with the
equivariant endofunctors of a `C`-module category. Evaluation and free
bimodule induction compute the dimension of this dual for a semisimple
algebra-module presentation. See EGNO, *Tensor Categories*, §7.16.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k]
section Algebra
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
  [IsAlgClosed k] {A : Mon C} [Nonempty (SimpleClass (RightModules A.X))]
  (e : MoritaDualEquivalence (C := C) (D := D) k (RightModules A.X))

include e in
/-- A Morita comparison over an indecomposable semisimple `C_A` gives
`FPdim(C) = FPdim(D)` over every algebraically closed field. -/
theorem globalFPDim_of_algebraModules (ss : ∀ m : RightModules A.X, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X)) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let := FusionCategory.reverseTensor (k := k) (C := D)
  exact (DualModuleCategory.globalFPDim_of_algebraPresentation k A e.equiv ss irr).symm.trans
    (fusionGlobalFPDim_reverse k)
omit [Nonempty (SimpleClass (RightModules A.X))] in
include e in
/-- For an exact right-module witness, `FPdim(C) = FPdim(D)`. Its
nonzeroness and indecomposability follow from the comparison itself. -/
theorem globalFPDim_of_exactAlgebraModules (ex : IsExactModuleAction C (RightModules A.X)) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let ss := ex.semisimple k
  let := e.nonempty_simples ss
  exact e.globalFPDim_of_algebraModules ss (e.indecomposable ss)

end Algebra
section General
universe v u w
variable {C : Type u} [Category.{v} C] [FusionCategory k C] {D : Type*} [Category* D] [FusionCategory k D]
  [IsAlgClosed k] {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [LinearModuleCategory C M k] (e : MoritaDualEquivalence (C := C) (D := D) k M)

include e in
/-- A categorical Morita comparison on an exact module category gives
`FPdim(C) = FPdim(D)`. Reconstruction and conjugation identify its
equivariant endofunctors with the dual on a category of algebra modules. -/
theorem globalFPDim (ex : IsExactModuleAction C M) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let : Projective (𝟙_ C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let ss := ex.semisimple k
  let := e.finiteAbelian ex
  obtain ⟨A, ⟨T⟩⟩ := ModuleInternalHom.exists_moduleEquivalence (C := C) k ss
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let e' := e.transport T
  let E := T.toFunctor.asEquivalence.symm
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have ss' := isFiniteSemisimple_of_equivalence E ss
  let := e'.nonempty_simples ss'
  exact e'.globalFPDim_of_algebraModules ss' (e'.indecomposable ss')

end General
end CatLib.MoritaDualEquivalence

namespace CatLib
open CategoryTheory MonoidalCategory
universe v u w
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [FusionCategory k C]
  {D : Type*} [Category* D] [FusionCategory k D]

/-- Categorical Morita equivalence of fusion categories over an algebraically
closed field preserves global Frobenius–Perron dimension. -/
theorem AreCategoricallyMoritaEquivalent.globalFPDim (h : AreCategoricallyMoritaEquivalent.{w,v} k C D) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  obtain ⟨M, _, _, _, _, _, ex, ⟨e⟩⟩ := h
  exact e.globalFPDim ex

end CatLib
