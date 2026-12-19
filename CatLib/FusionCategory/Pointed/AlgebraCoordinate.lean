/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:11:57 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BimoduleGenerators

/-! # Reading the subgroup cochain on arbitrary homogeneous generators -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra TwoCategory.Pointed
open MonObj
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => basis hω
variable {P Q R : GroupTheoreticalCategory hω H ψ hψ} {g i : G}
set_option backward.isDefEq.respectTransparency false

open GradedVec
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

def coordinate (a : H) (v : L a.val ⟶ (Alg).X) : k :=
  (fromLineLinearEquiv (Alg).X a.val v) ⟨a.property⟩

theorem coordinate_ne_zero (a : H) {v : L a.val ⟶ (Alg).X} (hv : v ≠ 0) :
    coordinate a v ≠ 0 := by
  intro e
  apply hv
  apply (fromLineLinearEquiv (Alg).X a.val).injective
  rw [map_zero]
  funext p
  exact e

theorem coordinate_smul (a : H) (v : L a.val ⟶ (Alg).X) (r : k) :
    coordinate a (r • v) = r * coordinate a v := by
  unfold coordinate
  rw [map_smul]
  rfl

local instance convolutionStruct (k G : Type u) [Field k] [Group G] :
    MonoidalCategoryStruct (Discrete G ⥤ ModuleCat.{u} k) :=
  (diagramConvolution k G).toMonoidalCategoryStruct

theorem coordinate_product (a b : H) (v : L a.val ⟶ (Alg).X) (w : L b.val ⟶ (Alg).X) :
    coordinate (a*b) (vertex hω a.val b.val rfl ≫ (v ⊗ₘ w) ≫ μ[(Alg).X]) =
      (ψ a b : k) * coordinate a v * coordinate b w := by
  let d := pureTensor (line k a.val).obj (line k b.val).obj (show a.val*b.val = _ from rfl)
    (lineVector a.val) (lineVector b.val)
  change (multiplication H (Set.toFinite _) ψ).app ⟨a.val*b.val⟩
    ((v.hom ⊗ₘ w.hom).app ⟨a.val*b.val⟩ ((fromLine (X := line k a.val ⊗ line k b.val) d).hom.app _
      (lineVector (a.val*b.val)))) ⟨(a*b).property⟩ = _
  rw [fromLine_vector]
  unfold d
  rw [tensorHom_pureTensor]
  exact multiplication_apply H (Set.toFinite _) ψ a.property b.property rfl _ _ _

end CatLib.GroupTheoreticalCategory
