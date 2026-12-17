/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:25:47 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.OddSquare
public import CatLib.FusionCategory.ModularHeight.FixedAlgebra
public import CatLib.FusionCategory.Dimension.LocalGlobal
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts

/-! # The local module of odd elements

The extension of the fixed algebra is connected étale in the local module
category. Its even projector splits through the relative tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits LocalModules MonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section Dimension
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {N M : C}

theorem fpDim_two (e : M ≅ (𝟙_ C) ⊞ N) (sq : N ⊗ N ≅ 𝟙_ C) :
    fusionFPDim ℂ M = 2 := by
  let := SimpleClass.fintype ℂ C
  let := FusionCategory.simpleUnit (C := C) ℂ
  have inv : IsTensorInvertible N := ⟨N, ⟨sq⟩, ⟨sq⟩⟩
  let := inv.simple
  have d : fusionFPDim ℂ N = 1 := by
    have h := fusionFPDim_iso ℂ sq
    rw [fusionFPDim_tensor, fusionFPDim_unit] at h
    have pos : 0 < fusionFPDim ℂ N := (fusionFPDim_iso ℂ (SimpleClass.repOfIso N)) ▸
      fusionFPDim_rep_pos ℂ (.of N)
    nlinarith
  rw [fusionFPDim_iso ℂ e, fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ C) N) biprod.total,
    fusionFPDim_unit, d]
  norm_num

end Dimension

section Extension
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B]
    (h : IsConnectedEtaleAlgebraObject ℂ A) (hB : IsConnectedEtaleAlgebraObject ℂ B)
    (i : B ⟶ A) [IsMonHom i] (q : A ⟶ B) (hi : i ≫ q = 𝟙 B)
    (lin : A ◁ i ≫ μ[A] ≫ q = q ▷ B ≫ μ[B])
    (a : A ⟶ A) (ha : μ[A] ≫ a = (a ⊗ₘ a) ≫ μ[A])
    (hne : a ≠ 𝟙 A) (fix : i ≫ a = i) (hq : q ≫ i = average a)

include h hi lin ha hne fix hq in
theorem exists_local_odd :
    letI := braidedFusion ℂ B hB
    letI := (braidedFusion ℂ B hB).rigid
    ∃ (N : LocalModules B) (j : N.obj.A ⟶ A), IsSplitMono j ∧ j ≫ a = -j ∧
      Nonempty (ofExtension i ≅ (𝟙_ _) ⊞ N) ∧ Nonempty (N ⊗ N ≅ 𝟙_ _) ∧
      (β_ N N).hom = 𝟙 _ ∧ fusionFPDim ℂ A = fusionFPDim ℂ B * 2 := by
  let := braidedFusion ℂ B hB
  let := (braidedFusion ℂ B hB).rigid
  let M := ofExtension i
  let F := forget B
  let := extensionAlgebra i
  let v : M ⟶ M := (IsLocalModule B).homMk ⟨a, by
    change a ▷ B ≫ A ◁ i ≫ μ[A] = (A ◁ i ≫ μ[A]) ≫ a
    rw [Category.assoc, ha, whiskerLeft_comp_tensorHom_assoc, fix,
      MonoidalCategory.tensorHom_def, Category.assoc]⟩
  let p : M ⟶ 𝟙_ (LocalModules B) := (IsLocalModule B).homMk ⟨q, by
    change q ▷ B ≫ μ[B] = (A ◁ i ≫ μ[A]) ≫ q
    rw [Category.assoc, lin]⟩
  have hp : η[M] ≫ p = 𝟙 _ := F.map_injective hi
  have hv : μ[M] ≫ v = (v ⊗ₘ v) ≫ μ[M] := by
    apply F.map_injective
    apply (cancel_epi (RightModules.tensorQuotient M.obj M.obj)).mp
    have nat := Functor.LaxMonoidal.μ_natural F v v
    simp only [F, forget_tensorator] at nat
    change _ ≫ F.map (extensionMul i ≫ v) = _ ≫ F.map ((v ⊗ₘ v) ≫ extensionMul i)
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    erw [← nat, extensionMul_fac i, Category.assoc, extensionMul_fac i]
    exact ha
  have ne : v ≠ 𝟙 M := fun z => hne (congrArg F.map z)
  have avg : p ≫ η[M] = average v := by
    apply F.map_injective
    rw [average, Functor.map_smul, Functor.map_add, F.map_id]
    exact hq
  have hm : IsConnectedEtaleAlgebraObject ℂ M := fromExtension_connectedEtale ℂ B i h
  obtain ⟨N,j,hj,ja,⟨e⟩,⟨sq⟩,br⟩ := exists_odd hm p hp v hv ne avg
  refine ⟨N,F.map j,inferInstance,?_,⟨e⟩,⟨sq⟩,br,?_⟩
  · have u := congrArg F.map ja
    rw [Functor.map_comp, Functor.map_neg] at u
    exact u
  · have d := fpDim_carrier ℂ B hB M
    rw [fpDim_two e sq] at d
    exact d

end Extension
end CatLib.ModularHeight
