/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:00:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskOrder
public import CatLib.FusionCategory.Frobenius.BlockInduction
public import CatLib.FusionCategory.Frobenius.DiskMap

/-! # Transport of colored disk braids across the change of model -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid FullFiber
open Functor.Monoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {I : Type u} {K : Type} {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {C : Type} [SmallCategory C] [FusionCategory ℂ C]
    (F : I → D) (E : D ≌ C) [BraidedCategory D] [BraidedCategory C] [E.functor.Braided] [E.functor.Linear ℂ]
    (τ : K ≃ I) {n m : ℕ}


open DiskMap
variable [Fintype I] [Fintype K] {w z : Fin n → K}

local notation "Q" => modelColors F E τ

omit [E.functor.Linear ℂ] in
theorem model_square (g : GroupOn n) (h : z ∘ endpointPerm n g = w) :
    Square (modelWord F E τ w) (modelWord F E τ z)
      (block F (τ ∘ w) (τ ∘ z) g) (block Q w z g) := by
  refine block_induction (fun w z b => Square (modelWord F E τ w) (modelWord F E τ z)
    (block F (τ ∘ w) (τ ∘ z) b) (block Q w z b)) ?_ ?_ ?_ ?_ ?_ g h
  · intro m t
    simp only [block,move,map_one,Aut.one_asIso,Iso.refl_hom,Category.id_comp,incl_proj]
    exact identity _
  · intro m t i j
    erw [block_zero Q,block_zero F (τ ∘ t) (τ i) (τ j)]
    let e := modelWord F E τ t
    let a (k) : Q k ≅ E.functor.obj (F (τ k)) := Iso.refl _
    have mid := (identity e).tensor (swap (a i) (a j))
    rw [id_tensorHom,id_tensorHom] at mid
    exact (DiskMap.associate e (a i) (a j)).comp (mid.comp
      ((DiskMap.associate e (a j) (a i)).symm (Iso.hom_inv_id _) (Iso.inv_hom_id _)))
  · intro m t s i k ih
    erw [block_succ Q,block_succ F (τ ∘ t) (τ ∘ s) (τ i) k]
    let a : Q i ≅ E.functor.obj (F (τ i)) := Iso.refl _
    have ht := ih.tensor (identity a)
    rw [tensorHom_id,tensorHom_id] at ht
    exact ht
  · intro m t y s c d hd _ ih jh
    have hd' : (τ ∘ y) ∘ endpointPerm m d = τ ∘ t := by rw [Function.comp_assoc,hd]
    rw [block_mul F _ _ _ c d hd',block_mul Q t y s c d hd]
    exact ih.comp jh
  · intro m t s d hd ih
    have hd' : (τ ∘ s) ∘ endpointPerm m d = τ ∘ t := by rw [Function.comp_assoc,hd]
    apply ih.symm
    · exact block_inverse F hd'
    · rw [← block_mul Q s t s d d⁻¹ (matching_inverse hd),mul_inv_cancel]
      simp [block,move]

theorem model_action (g : GroupOn n) (h : z ∘ endpointPerm n g = w)
    (x : 𝟙_ D ⟶ word F (τ ∘ w)) :
    modelSpace F E τ z (x ≫ block F (τ ∘ w) (τ ∘ z) g) =
      modelSpace F E τ w x ≫ block Q w z g := by
  have sq := model_square F E τ g h
  unfold Square at sq
  have app (u : Fin n → K) (v : 𝟙_ D ⟶ word F (τ ∘ u)) :
      modelSpace F E τ u v =
      (εIso E.functor).hom ≫ E.functor.map v ≫ (modelWord F E τ u).inv := by
    change ((εIso E.functor).hom ≫ E.functor.map v) ≫ _ = _
    rw [Category.assoc,Iso.symm_hom]
  apply (cancel_mono (modelWord F E τ z).hom).mp
  rw [app,app,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,
    Category.assoc,Category.assoc,Category.assoc,← sq,Iso.inv_hom_id_assoc,Functor.map_comp]

end CatLib.Frobenius.Disk
