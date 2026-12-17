/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:50:01 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralAlgebraPoint
public import CatLib.FusionCategory.Pointed.SubgroupFullCenter

/-! # Existence of a graded point

Choose a simple U(L)-module and its orbit under the graded lines. The orbit
is a module category for a twisted subgroup algebra k_ψ[K]. Restriction of
the L-action gives L → Z(k_ψ[K]), hence U(L) → k_ψ[K]. Reading its
homogeneous coefficients supplies the required point.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec GradedVec.SubgroupAlgebra FusionCenter
open scoped Classical MonObj CategoryTheory.Obj
universe u
variable {G k : Type u} [Group G] [Finite G] [Field k] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} {L : Center (TwistedGradedVec ω h)} [MonObj L]
    {K : Subgroup G} {ψ : K → K → kˣ} {hψ : IsSubgroupAlgebraCochain ω K ψ}
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
local notation "T" => TwistedGradedVec ω h
local notation "U" => Center.forget T
local notation "A" => algebra K (Set.toFinite _) ψ hψ h
local notation "Vₖ" => ObjectProperty.FullSubcategory.obj (supportedLines k (K : Set G) (Set.toFinite _))
local notation "Vₗ" => ObjectProperty.FullSubcategory.obj (Sigma.fst L)

namespace GradedPoint
variable (f : (Center.forget (TwistedGradedVec ω h)).mapMon.obj (Mon.mk L) ⟶
  GradedVec.SubgroupAlgebra.algebra K (Set.toFinite _) ψ hψ h)

/-- The degree-a coefficient of φ : U(L) → k_ψ[K], extended by zero off K. -/
def coefficientAt (a : G) : fiber L a →ₗ[k] k :=
  if ha : a ∈ K then
    { toFun := fun v => f.hom.hom.app ⟨a⟩ v ⟨ha⟩
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  else 0

theorem coefficientAt_unit :
    coefficientAt f 1 (unitElement L) = (↑(ψ 1 1)⁻¹ : k) := by
  have e := IsMonHom.one_hom f.hom
  change (𝟙 _ ≫ η[L].f) ≫ f.hom = _ at e
  rw [Category.id_comp] at e
  have eq := congrArg (fun m : 𝟙_ T ⟶ (A).X =>
    m.hom.app ⟨1⟩ (unitVector (k := k) (rfl : (1 : G) = 1)) ⟨K.one_mem⟩) e
  rw [coefficientAt,dite_eq_left K.one_mem]
  exact eq.trans (unitMap_one K (Set.toFinite _) ψ _)

/-- An algebra map into k_ψ[K] multiplies homogeneous coefficients with weight ψ. -/
theorem coefficientAt_mul {a b t : G} (p : a*b=t) (v : fiber L a) (w : fiber L b) :
    coefficientAt f t (gradedMul L p v w) =
      ((if e : a ∈ K ∧ b ∈ K then ψ ⟨a,e.1⟩ ⟨b,e.2⟩ else 1 : kˣ) : k) *
        coefficientAt f a v * coefficientAt f b w := by
  have m := IsMonHom.mul_hom f.hom
  change (𝟙 _ ≫ μ[L].f) ≫ f.hom = _ at m
  rw [Category.id_comp] at m
  have eq := congrArg (fun g : L.1 ⊗ L.1 ⟶ (A).X =>
    g.hom.app ⟨t⟩ (pureTensor Vₗ Vₗ p v w)) m
  let F : Vₗ ⟶ Vₖ := f.hom.hom
  change F.app _ (gradedMul L p v w) =
    (multiplication K (Set.toFinite _) ψ).app ⟨t⟩
      ((F ⊗ₘ F).app ⟨t⟩ (pureTensor Vₗ Vₗ p v w)) at eq
  rw [tensorHom_pureTensor] at eq
  by_cases ha : a ∈ K
  · by_cases hb : b ∈ K
    · have ht : t ∈ K := p ▸ K.mul_mem ha hb
      rw [coefficientAt,dite_eq_left ht,coefficientAt,dite_eq_left ha,coefficientAt,
        dite_eq_left hb,dite_eq_left (And.intro ha hb)]
      exact (congrFun eq ⟨ht⟩).trans (multiplication_apply K (Set.toFinite _) ψ ha hb p _ _ _)
    · erw [off_zero K (Set.toFinite _) hb (F.app _ w),pureTensor_zero_right,map_zero] at eq
      simp only [coefficientAt,hb,↓reduceDIte,LinearMap.zero_apply,mul_zero]
      split
      · exact congrFun eq _
      · rfl
  · erw [off_zero K (Set.toFinite _) ha (F.app _ v),pureTensor_zero_left,map_zero] at eq
    simp only [coefficientAt,ha,↓reduceDIte,LinearMap.zero_apply,mul_zero,zero_mul]
    split
    · exact congrFun eq _
    · rfl

/-- Extract a graded point from a morphism of algebras U(L) → k_ψ[K]. -/
def ofSubgroupMap (n : IsNormalizedAssociator ω) : GradedPoint L where
  eval := coefficientAt f
  weight a b := if e : a ∈ K ∧ b ∈ K then ψ ⟨a,e.1⟩ ⟨b,e.2⟩ else 1
  unit := by
    rw [dite_eq_left (And.intro K.one_mem K.one_mem)]
    exact coefficientAt_unit f
  unit_symm a := by
    by_cases ha : a ∈ K
    · rw [dite_eq_left (And.intro K.one_mem ha),dite_eq_left (And.intro ha K.one_mem)]
      have l := hψ.left_unit ⟨a,ha⟩
      have r := hψ.right_unit ⟨a,ha⟩
      rw [n.left,inv_one] at l
      rw [n.right] at r
      exact mul_left_cancel (l.trans r.symm)
    · simp [ha]
  mul := coefficientAt_mul f

end GradedPoint

attribute [local instance] centerRigid FusionCategory.center
variable [IsAlgClosed k] [CharZero k]

/-- Every connected étale algebra admits an algebra map U(L) → k_ψ[K]
from restriction to a simple module orbit. -/
theorem exists_subgroupMap (hL : IsConnectedEtaleAlgebraObject k L) :
    ∃ (K : Subgroup G) (ψ : K → K → kˣ) (hψ : IsSubgroupAlgebraCochain ω K ψ),
      Nonempty ((U).mapMon.obj (Mon.mk L) ⟶ algebra K (Set.toFinite _) ψ hψ h) := by
  let := hL.1.1
  let : FiniteAbelianCategory k (RightModules ((U).obj L)) :=
    RightModules.finiteAbelian k ((U).mapMon.obj (Mon.mk L))
  obtain ⟨ss,⟨s⟩⟩ := hL.underlying_modules
  obtain ⟨H,φ,hφ,F,full,faithful,_⟩ := exists_subgroupEmbedding ω h ss s
  let B := algebra H (Set.toFinite _) φ hφ h
  let P := FullCenter.ofFusion k B.X
  let f : Mon.mk L ⟶ Mon.mk P.obj := ⟨P.restrictHom L F.toFunctor⟩
  exact ⟨H,φ,hφ,⟨(U).mapMon.map f ≫ P.universalHom⟩⟩

/-- Existence of homogeneous coordinates χ on a connected étale algebra. -/
theorem nonempty_gradedPoint (n : IsNormalizedAssociator ω)
    (hL : IsConnectedEtaleAlgebraObject k L) : Nonempty (GradedPoint L) := by
  obtain ⟨_,_,_,⟨f⟩⟩ := exists_subgroupMap hL
  exact ⟨GradedPoint.ofSubgroupMap f n⟩

end CatLib.TwistedGradedVec
