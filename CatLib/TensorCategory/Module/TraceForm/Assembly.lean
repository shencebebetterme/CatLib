/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:57:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.CenterFactor
public import CatLib.TensorCategory.Pivotal.SphericalTrace
public import CatLib.TensorCategory.Pivotal.PivotalDimension
public import CatLib.FusionCategory.Center.Fusion

/-! # Assembling a finite family of algebra factors -/

@[expose] public section
noncomputable section
namespace CatLib.AlgebraFactor
open CategoryTheory MonoidalCategory MonObj Limits FrobeniusPairing FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {I : Type*} [Fintype I] {A : C} [MonObj A]
  {B : I → C} [∀ i, MonObj (B i)] (e : ∀ i, AlgebraFactor A (B i))
  (total : (∑ i, (e i).proj ≫ (e i).inc) = 𝟙 A)

include total in
theorem center_total (P : FullCenter A) (Q : ∀ i, FullCenter (B i)) :
    (∑ i, ((e i).center P (Q i)).proj ≫ ((e i).center P (Q i)).inc) = 𝟙 P.obj := by
  apply P.hom_ext
  let F := Center.forget C
  change F.map (∑ i, (e i).projection P (Q i) ≫ (e i).inclusion P (Q i)) ≫ P.map =
    𝟙 _ ≫ P.map
  rw [F.map_sum,Preadditive.sum_comp,Category.id_comp]
  conv_rhs => rw [← Category.comp_id P.map,← total,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((e i).projection P (Q i)).f ≫ ((e i).inclusion P (Q i)).f) ≫ P.map = _
  rw [Category.assoc,inclusion_map,projection_map_assoc]

omit [Fintype I] in
theorem center_orthogonal (P : FullCenter A) (Q : ∀ i, FullCenter (B i))
    (orth : ∀ i j, i ≠ j → (e i).inc ≫ (e j).proj = 0) (i j) (h : i ≠ j) :
    ((e i).center P (Q i)).inc ≫ ((e j).center P (Q j)).proj = 0 := by
  apply (Q j).hom_ext
  change (((e i).inclusion P (Q i)).f ≫ ((e j).projection P (Q j)).f) ≫ (Q j).map =
    (0 : (Q i).obj.1 ⟶ (Q j).obj.1) ≫ (Q j).map
  rw [Category.assoc,projection_map,inclusion_map_assoc,orth i j h,comp_zero,zero_comp]

include total in
theorem assemble [RightRigidCategory C] (p : PivotalStructure C)
    (h : ∀ i, Nondegenerate p (B i)) : Nondegenerate p A := by
  let (i : I) : IsIso (toDual (regularTrace p (B i))) := h i
  let g (i : I) := (e i).incᘁ ≫ inv (toDual (regularTrace p (B i))) ≫ (e i).inc
  refine ⟨⟨∑ i, g i,?_,?_⟩⟩
  · rw [Preadditive.comp_sum,← total]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    rw [← Category.assoc,← transpose_proj,Category.assoc,IsIso.hom_inv_id_assoc]
  · have w : (∑ i, ((e i).proj ≫ (e i).inc)ᘁ) = 𝟙 (Aᘁ : C) := by
      rw [← rightAdjointMate_id (X := A)]
      conv_rhs => rw [← total]
      simp [rightAdjointMate,whiskerLeft_sum,sum_whiskerRight,
        Preadditive.comp_sum,Preadditive.sum_comp]
    rw [Preadditive.sum_comp,← w]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    rw [Category.assoc,Category.assoc,transpose,IsIso.inv_hom_id_assoc,comp_rightAdjointMate]

end CatLib.AlgebraFactor

namespace CatLib.AlgebraFactor
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  {I : Type*} [Fintype I] {A : C} [MonObj A] {B : I → C} [∀ i, MonObj (B i)]

theorem multiplicity (X : C) (e : ∀ i, AlgebraFactor A (B i))
    (total : (∑ i, (e i).proj ≫ (e i).inc) = 𝟙 A)
    (orth : ∀ i j, i ≠ j → (e i).inc ≫ (e j).proj = 0) :
    Module.finrank k (X ⟶ A) = ∑ i, Module.finrank k (X ⟶ B i) := by
  let w : (X ⟶ A) ≃ₗ[k] (∀ i, X ⟶ B i) := {
    toFun f i := f ≫ (e i).proj
    invFun g := ∑ i, g i ≫ (e i).inc
    left_inv f := by simp [← Preadditive.comp_sum,total]
    right_inv g := by
      funext j
      dsimp only
      rw [Preadditive.sum_comp,Finset.sum_eq_single j]
      · simp
      · intro i _ h
        rw [Category.assoc,orth i j h,comp_zero]
      · simp
    map_add' f g := by ext; simp
    map_smul' a f := by ext; simp }
  rw [w.finrank_eq,Module.finrank_pi_fintype]

theorem dimension (p : PivotalStructure C) (e : ∀ i, AlgebraFactor A (B i))
    (total : (∑ i, (e i).proj ≫ (e i).inc) = 𝟙 A) :
    pivotalDimension k p A = ∑ i, pivotalDimension k p (B i) := by
  unfold pivotalDimension
  rw [← map_sum]
  apply congrArg
  apply End.ext
  rw [End.sum_asHom]
  simp_rw [← p.leftTrace_id]
  change pivotalEndTrace p (𝟙 A) = ∑ i, pivotalEndTrace p (𝟙 (B i))
  rw [← total,pivotalEndTrace_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [pivotalEndTrace_cyclic,split]

end CatLib.AlgebraFactor
