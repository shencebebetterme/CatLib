/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:37:06 +08:00
-/
module

public import CatLib.FusionCategory.Center.ModularDescent
public import CatLib.FusionCategory.Indicators.GeneralizedIndicator
public import CatLib.Modular.CategoricalDimensionQuotient

/-! # The vacuum is fixed by indicator-preserving congruence transformations

Ng–Schauenburg, Lemma 6.5. The degree-one, winding-zero indicator counts
forgetful multiplicities. Their dimension-weighted sum is the vacuum row
of the normalized categorical inversion matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection
open scoped Classical MatrixGroups InnerProductSpace
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "V" => EuclideanSpace ℂ L
local notation "D" => ∑ a : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep a)^2
local notation "ρ" => centerModularRepresentation p hs r ht
local notation "vac" => fusionUnitClass (C := Center C) ℂ

/-- The linear extension of the generalized indicator to the simple basis. -/
def centerIndicator (Y : C) (m : ℕ) (l : ℤ) (v : V) : ℂ :=
  ∑ j : L, v j * generalizedIndicator p r ht j Y m l

theorem centerIndicator_vacuum_row (v : V) :
    ρ ModularGroup.S v vac =
      (∑ a : SimpleClass C, centerIndicator p r ht a.rep 0 0 v * pivotalDimension ℂ p a.rep) / D := by
  have row (j : L) : ρ ModularGroup.S (basisVector j) vac = pivotalDimension ℂ p j.rep.1 / D := by
    unfold centerModularRepresentation
    rw [(exists_center_modular_representation p hs r ht).choose_spec.1 j vac,sMatrix_swap,
      ModularDimension.sMatrix_vacuum,centerDimension_eq_pivotalDimension p r ht]
  have expand : ∑ j : L, v j • basisVector j = v := by
    simpa [basisVector] using (EuclideanSpace.basisFun L ℂ).sum_repr v
  calc
    _ = ∑ j : L, v j * (pivotalDimension ℂ p j.rep.1 / D) := by
      conv_lhs => rw [←expand,map_sum]
      change EuclideanSpace.projₗ vac (∑ j : L, ρ ModularGroup.S (v j • basisVector j))=_
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact congrArg (v j * ·) (row j)
    _ = _ := by
      simp only [centerIndicator,show (0:ℤ)=((0:ℕ):ℤ) from rfl,generalizedIndicator_degree_one,
        pow_zero,mul_one,Finset.sum_mul,Finset.sum_div]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [pivotalDimension_sum_simples ℂ p j.rep.1,Finset.sum_div,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [simple_hom_finrank_swap ℂ i.rep j.rep.1]; ring

/-- Equality of the degree-one, zero-winding indicators under a normal
subgroup forces the vacuum vector to be fixed by that subgroup. -/
theorem centerVacuum_fixed_of_indicator_invariance (K : Subgroup SL(2,ℤ)) [K.Normal]
    (invariant : ∀ g∈K, ∀ (a : SimpleClass C) (v : V),
      centerIndicator p r ht a.rep 0 0 (ρ g v)=centerIndicator p r ht a.rep 0 0 v)
    (g : SL(2,ℤ)) (hg : g∈K) : ρ g (basisVector vac)=basisVector vac := by
  have first (h : SL(2,ℤ)) (hh : h∈K) (v : V) :
      ρ ModularGroup.S (ρ h v) vac=ρ ModularGroup.S v vac := by
    rw [centerIndicator_vacuum_row p hs r ht,centerIndicator_vacuum_row p hs r ht]
    simp only [invariant h hh]
  have coord (v : V) : ρ g v vac=v vac := by
    let s := ModularGroup.S
    have mem : s⁻¹*g*(s⁻¹)⁻¹∈K := Subgroup.Normal.conj_mem inferInstance g hg s⁻¹
    have eq := first _ mem (ρ s⁻¹ v)
    simp only [inv_inv,map_mul,map_inv,LinearIsometryEquiv.coe_mul,Function.comp_apply] at eq
    simpa [s] using eq
  apply ext_inner_right ℂ
  intro v
  obtain ⟨w,rfl⟩ := (ρ g).surjective v
  rw [(ρ g).inner_map_map]
  simpa [basisVector,EuclideanSpace.inner_single_left] using (coord w).symm

end CatLib.FusionCenter
