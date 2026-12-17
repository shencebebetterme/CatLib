/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:29:24 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.TwistedTensor
public import CatLib.Models.FiniteGroupRepresentations.Isocategorical
public import CatLib.FusionCategory.Center.LagrangianRank

/-! # The tensor equivalence for a transgressed group law -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
open CategoryTheory MonoidalCategory
open scoped TensorProduct
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A
variable {V U : FDRep ℂ G}
local notation "C" => FDRep ℂ G
namespace System
variable {D} (S : D.System) [Finite G]
attribute [local instance] Fintype.ofFinite
local notation "T" => S.Twist
local notation "F" => S.functor

instance : (F).Additive where
  map_add := by intros; rfl

theorem map_hom (f : V ⟶ U) : ((F).map f).hom = f.hom := rfl

instance : (F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := S.unitIso
  μIso := S.tensorIso
  μIso_hom_natural_left := by
    intro X Y f Z
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply D.tensor_ext (V := X) (U := Z)
    intro χ ψ v w h e
    change S.tensor Y Z (f.hom.hom.hom v ⊗ₜ[ℂ] w) =
      TensorProduct.map f.hom.hom.hom (LinearMap.id : Module.End ℂ Z)
        (S.tensor X Z (v ⊗ₜ[ℂ] w))
    rw [S.tensor_apply (h.map f) e,S.tensor_apply h e,map_smul]
    rfl
  μIso_hom_natural_right := by
    intro X Y Z f
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply D.tensor_ext (V := Z) (U := X)
    intro χ ψ v w h e
    change S.tensor Z Y (v ⊗ₜ[ℂ] f.hom.hom.hom w) =
      TensorProduct.map (LinearMap.id : Module.End ℂ Z) f.hom.hom.hom
        (S.tensor Z X (v ⊗ₜ[ℂ] w))
    rw [S.tensor_apply h (e.map f),S.tensor_apply h e,map_smul]
    rfl
  associativity := by
    intro X Y Z
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro x y z
    simp only [Action.comp_hom,map_hom,Action.associator_hom_hom]
    change TensorProduct.assoc ℂ X Y Z (S.tensor (X ⊗ Y) Z
      (S.tensor X Y (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      S.tensor X (Y ⊗ Z) (x ⊗ₜ[ℂ] S.tensor Y Z (y ⊗ₜ[ℂ] z))
    rw [← D.sum_proj (V := X) x, ← D.sum_proj (V := Y) y, ← D.sum_proj (V := Z) z]
    simp only [TensorProduct.sum_tmul,TensorProduct.tmul_sum,map_sum]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ψ _ =>
      Finset.sum_congr rfl fun χ _ => ?_
    have h := D.proj_weight (V := X) χ x
    have e := D.proj_weight (V := Y) ψ y
    have a := D.proj_weight (V := Z) τ z
    rw [S.tensor_apply h e,S.tensor_apply e a]
    simp only [TensorProduct.smul_tmul,TensorProduct.tmul_smul,map_smul]
    rw [S.tensor_apply (h.tensor e) a,
      S.tensor_apply h (e.tensor a),map_smul,TensorProduct.assoc_tmul,smul_smul,smul_smul,
      map_mul,MonoidHom.mul_apply,map_mul,Units.val_mul,Units.val_mul]
    congr 1
    ac_rfl
  left_unitality := by
    intro X
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply D.tensor_ext (V := 𝟙_ C) (U := X)
    intro χ ψ z v _ e
    simp only [Action.comp_hom,map_hom,Action.leftUnitor_hom_hom]
    change z • v = TensorProduct.lid ℂ X (S.tensor (𝟙_ C) X (z ⊗ₜ[ℂ] v))
    rw [S.tensor_apply (unit_weight D z) e,map_one,MonoidHom.one_apply,Units.val_one,one_smul]
    rfl
  right_unitality := by
    intro X
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply D.tensor_ext (V := X) (U := 𝟙_ C)
    intro χ ψ v z h _
    simp only [Action.comp_hom,map_hom,Action.rightUnitor_hom_hom]
    change z • v = TensorProduct.rid ℂ X (S.tensor X (𝟙_ C) (v ⊗ₜ[ℂ] z))
    rw [S.tensor_apply h (unit_weight D z),map_one,Units.val_one,one_smul]
    rfl }

instance : (F).IsEquivalence := by
  apply FusionImage.isEquivalence_of_globalFPDim ℂ _ (Functor.FullyFaithful.ofFullyFaithful _)
  rw [FiniteGroupRepresentations.globalFPDim,FiniteGroupRepresentations.globalFPDim,S.card]

/-- Etingof–Gelaki, Theorem 1.3(1). -/
theorem isocategorical : Isocategorical G (T) :=
  ⟨(F).asEquivalence, inferInstanceAs (F).Additive, inferInstanceAs (F).Monoidal,
    inferInstanceAs ((F).Linear ℂ)⟩

end System
end Datum
end CatLib.Isocategorical
