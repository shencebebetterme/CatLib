/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:21:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SubgroupAlgebra

/-! # Inclusions of graded subgroup algebras -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {H K : Subgroup G} (i : H ≤ K)
  {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
  {ψ : H → H → kˣ} {φ : K → K → kˣ}
  (hψ : IsSubgroupAlgebraCochain ω H ψ) (hφ : IsSubgroupAlgebraCochain ω K φ)
local notation "V" S => ObjectProperty.FullSubcategory.obj (supportedLines k ((S : Subgroup G) : Set G) (Set.toFinite _))

def includeLines (k : Type u) [Field k] {G : Type u} [Group G] [Finite G]
    {H K : Subgroup G} (_i : H ≤ K) :
    (supportedLines k (H : Set G) (Set.toFinite _)).obj ⟶
    (supportedLines k (K : Set G) (Set.toFinite _)).obj :=
  Discrete.natTrans fun ⟨x⟩ => if hx : x ∈ H then ModuleCat.ofHom {
    toFun := fun v _ => v ⟨hx⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } else 0

theorem includeLines_apply {x : G} (hx : x ∈ H) (v : (V H).obj ⟨x⟩) (p : PLift (x ∈ K)) :
    (includeLines k i).app ⟨x⟩ v p = v ⟨hx⟩ := by
  simp only [includeLines, Discrete.natTrans, dite_eq_left hx]
  rfl

/-- Cochains agreeing on a subgroup give a homomorphism of algebra objects. -/
def inclusion (agree : ∀ x y : H, ψ x y = φ (Subgroup.inclusion i x) (Subgroup.inclusion i y)) :
    algebra H (Set.toFinite _) ψ hψ hω ⟶ algebra K (Set.toFinite _) φ hφ hω where
  hom := ObjectProperty.homMk (includeLines k i)
  isMonHom_hom := {
    one_hom := by
      apply ObjectProperty.hom_ext (IsFinite k G)
      change unitMap H (Set.toFinite _) ψ ≫ includeLines k i = unitMap K (Set.toFinite _) φ
      apply NatTrans.ext
      funext ⟨x⟩
      by_cases hx : x = 1
      · subst x
        apply ModuleCat.hom_ext
        ext v
        funext p
        rw [NatTrans.comp_app,ModuleCat.comp_apply,includeLines_apply i H.one_mem]
        have e : ψ 1 1 = φ 1 1 := agree 1 1
        simp [unitMap,Discrete.natTrans,e]
        rfl
      · simp [unitMap,Discrete.natTrans,hx]
    mul_hom := by
      apply ObjectProperty.hom_ext (IsFinite k G)
      change multiplication H (Set.toFinite _) ψ ≫ includeLines k i =
        (includeLines k i ⊗ₘ includeLines k i) ≫ multiplication K (Set.toFinite _) φ
      apply homogeneousTensor_ext
      intro a b x y
      by_cases ha : a ∈ H
      · by_cases hb : b ∈ H
        · funext p
          simp only [NatTrans.comp_app,ModuleCat.comp_apply,tensorHom_pureTensor]
          erw [includeLines_apply i (H.mul_mem ha hb),multiplication_apply H _ ψ ha hb,
            multiplication_apply K _ φ (i ha) (i hb),includeLines_apply i ha,
            includeLines_apply i hb,agree ⟨a,ha⟩ ⟨b,hb⟩]
          rfl
        · simp [off_zero H (Set.toFinite _) hb y]
      · simp [off_zero H (Set.toFinite _) ha x] }

end CatLib.GradedVec.SubgroupAlgebra
