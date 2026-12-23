/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:39:49 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.SubgroupExtension
public import CatLib.TensorCategory.Factorization.SubgroupExtension

/-! # Kernels and prescribed duals in exact factorizations of fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits MonoidalOpposite
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts Bimodule.linearModuleCategory
attribute [local instance] RightExactModuleFunctor.abelian
set_option maxRecDepth 4600
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
universe v

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    {P K : Type (v+1)} [Category.{v} P] [Category.{v} K]
    [FusionCategory k P] [FusionCategory k K] (A B : Mon P)
local notation "R" => RightModules A.X
local notation "S" => RightModules B.X

/-- Keep the kernel K and its Morita equivalence at A. Realize the second
factor by the dual at B in bimodule order, uniformly in the extension. -/
def MixedAt (r : MoritaDualEquivalence (C:=P) (D:=K) k (R)) : Prop :=
  ∃ (D : Type (v+1)) (_ : Category.{v} D) (_ : FusionCategory k D),
    Nonempty (MoritaDualEquivalence (C:=P) (D:=D) k (S)) ∧ MixedExtensions k A B r D

theorem mixed_at [Simple (RightModules.regular A.X)] [Simple (RightModules.regular B.X)]
    (r : MoritaDualEquivalence (C:=P) (D:=K) k (R)) : MixedAt k A B r := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k B.X
  let := RightModules.simple_bimodule k A
  let := RightModules.simple_bimodule k B
  have ex := Bimodule.exact_of_simple k A
  have ey := Bimodule.exact_of_simple k B
  have nz : ∃ n : (S), ¬ IsZero n := ⟨RightModules.regular B.X,Simple.not_isZero _⟩
  obtain ⟨Q,_,_,d,_⟩ := DualModel.exists_evaluation ey (FullCenter.indecomposable_of_simple k B).1 nz
  let := d.fusion ey
  let := FusionCategory.ofExisting k Q
  let := FusionCategory.reverseTensor Q k
  exact ⟨Qᴹᵒᵖ,inferInstance,inferInstance,⟨d.witness⟩,mixed_extensions k A B r d.witness ex ey⟩

end CatLib.RelativeSequence

namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open GradedVec.SubgroupAlgebra RelativeSequence
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts Bimodule.linearModuleCategory
set_option maxRecDepth 4600
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    [Finite G] [IsAlgClosed k] [CharZero k]
    (hω : IsAssociatorCocycle ω) (H : Subgroup G) (ψ : H → H → kˣ)
    (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "A" => algebra H (Set.toFinite _) ψ hψ hω
local notation "M" => RightModules (A).X

/-- Gelaki Example 4.3(ii) with any fusion quotient and the given
subgroup-algebra module over the twisted graded category. -/
theorem graded_kernel :
    letI := RightModules.finiteAbelian_of_preservesFiniteColimits k (A).X
    letI := Bimodule.linearModuleCategory k (A)
    ∀ {C V : Type (u+1)} [Category.{u} C] [Category.{u} V] [FusionCategory k C]
      [Abelian V] [Linear k V] [FiniteAbelianCategory k V]
      {T : DeligneTensorProduct.{u,u+1} k C (M) V} (X : Extension (TwistedGradedVec ω hω) T)
      [IsFusionCategory k X.middle], Extension.Prescribed (subgroup_witness hω H ψ hψ) X := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (A).X
  let := Bimodule.linearModuleCategory k (A)
  let := simple_regular H (Set.toFinite _) ψ hω hψ
  let := RightModules.simple_bimodule k (A)
  intro C V _ _ _ _ _ _ T X _
  have ex := RightModules.exactAction_of_separable k (A).X (separable hω H ψ hψ)
  exact Extension.prescribed_partner _ X ((FullCenter.indecomposable_of_simple k (A)).1.transitive k ex)
    (subgroup_witness hω H ψ hψ).exists_nonzero

end CatLib.GroupTheoreticalCategory
