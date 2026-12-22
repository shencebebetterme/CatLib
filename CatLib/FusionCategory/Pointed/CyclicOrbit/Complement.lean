/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:58:10 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Intersections
public import CatLib.FusionCategory.Deligne.CenterCriterion

/-! # Complementary cyclic supports in the orbit of the canonical Lagrangian -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "V" => Untwisted k G
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))


namespace TwistedGradedVec
open DoubleTriple BraidedAutEquivClass FiniteGroupRepresentations
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)

variable (k G) in
theorem canonical_diagonal :
    S₀ = (diagonal kˣ (⊥ : Subgroup G)).subcategory (h₀) := by
  let := symmetricFusionStructure k G
  let := SimpleClass.fintype k (V)
  let γ := lineGrading (h₀)
  have sur : γ.IsFaithful := (degreeClasses (h₀)).symm.surjective
  let F := γ.representationFunctor
  let ff := γ.representationFullyFaithful sur
  let n := trivial_normalized (𝕜 := k) G
  have t : (S₀).IsRibbonLagrangian (centerRibbon (h₀)) :=
    (canonicalCopy (𝕜 := k) G).property.lagrangian
  have d : diagonal kˣ (⊥ : Subgroup G) = fluxTriple n ⊥ := DoubleTriple.ext rfl rfl rfl
  rw [← t.1,d]
  apply eq_of_properties
  intro X
  rw [subcategory_property _ n,fluxTriple_iff]
  refine (FusionImage.centralizer_property k F ff X).trans
    ((γ.centralizes_all_representations_iff X).trans ?_)
  constructor
  · intro h a ha
    exact Subgroup.mem_bot.mpr (((degreeClasses (h₀)).symm_apply_apply a).symm.trans
      (h _ ((hasFlux_iff_map (h₀) X a).mp ha)))
  · intro h i f
    obtain ⟨a,rfl⟩ := (degreeClasses (h₀)).surjective i
    exact ((degreeClasses (h₀)).symm_apply_apply _).trans
      (Subgroup.mem_bot.mp (h _ ((hasFlux_iff_map (h₀) X a).mpr f)))

variable (R : Subgroup G) [R.Normal] [IsCyclic R]
    (maximal : ∀ U : Subgroup G, U.Normal → IsMulCommutative U → U ≤ R)

omit [R.Normal] in
include maximal in
theorem diagonal_image (U : Subgroup G) [U.Normal] [IsMulCommutative U] (a : A) :
    ∃ W : Subgroup G, ∃ _ : W.Normal, ∃ _ : IsCyclic W, W ≤ R ∧
      a • (show Sub from (diagonal kˣ U).subcategory (h₀)) = (diagonal kˣ W).subcategory (h₀) := by
  let n := trivial_normalized (𝕜 := k) G
  have p := (lagrangian_iff (h₀) n _).mpr (diagonal_alternating kˣ U)
  have s := p.smul_over (centerRibbon_perron (h₀)) a
  obtain ⟨⟨Q,hq⟩,e⟩ := (lagrangianClassification (h₀) n).surjective ⟨_,s⟩
  have le := maximal Q.K Q.normalK hq.abelian
  let : IsCyclic Q.K := isCyclic_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  refine ⟨Q.K,Q.normalK,inferInstance,le,?_⟩
  exact (congrArg Subtype.val e).symm.trans
    (congrArg (fun P : DoubleTriple w => P.subcategory (h₀)) hq.eq_diagonal)

include maximal in
/-- The images of the two extremal Lagrangians have complementary
supports. Their intersection has the least possible dimension. -/
theorem complementary_supports (a : A) (U : Subgroup G) [U.Normal] [IsMulCommutative U]
    (hU : a • S₀ = (diagonal kˣ U).subcategory (h₀)) :
    ∃ W : Subgroup G, U ⊓ W = ⊥ ∧ U ⊔ W = R := by
  let := SimpleClass.fintype k (Center (V))
  obtain ⟨W,nw,cw,le,hW⟩ := diagonal_image R maximal R a
  have eq := fpDim_smul_inf a (S₀) (show Sub from (diagonal kˣ R).subcategory (h₀))
  rw [hU,hW,canonical_diagonal,diagonal_intersection_dim,diagonal_intersection_dim,
    bot_inf_eq,bot_sup_eq,Subgroup.card_bot,Nat.cast_one,one_mul] at eq
  have count : Nat.card ↥(U ⊓ W : Subgroup G) * (U ⊔ W).index = R.index := by exact_mod_cast eq
  have small : U ⊔ W ≤ R := sup_le (maximal U inferInstance inferInstance) le
  have i : (U ⊔ W).index ≤ R.index := by
    rw [← count]
    exact Nat.le_mul_of_pos_left _ Nat.card_pos
  have top := small.eq_or_lt.resolve_right (fun lt => (Subgroup.index_strictAnti lt).not_ge i)
  rw [top] at count
  have card := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero R.index_ne_zero_of_finite)
    (count.trans (one_mul _).symm)
  refine ⟨W,?_,top⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge bot_le
  rw [Subgroup.card_bot,card]

omit [R.Normal] in
include maximal in
theorem orbit_square (a : A) : (a ^ 2) • S₀ = S₀ := by
  let := SimpleClass.fintype k (Center (V))
  obtain ⟨U,nu,cu,hU,e⟩ := diagonal_image R maximal ⊥ a
  obtain ⟨W,nw,cw,hW,f⟩ := diagonal_image R maximal ⊥ a⁻¹
  have i := fpDim_smul_inf a (S₀) (a⁻¹ • S₀)
  rw [smul_inv_smul,canonical_diagonal,e,f,inf_comm,diagonal_intersection_dim,
    diagonal_intersection_dim,bot_inf_eq,bot_inf_eq,bot_sup_eq,bot_sup_eq] at i
  have ie : U.index = W.index := by
    rw [Subgroup.card_bot,Nat.cast_one,one_mul,one_mul] at i
    exact_mod_cast i
  have ce : Nat.card U = Nat.card W := Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero U.index_ne_zero_of_finite) (by rw [U.card_mul_index,ie,W.card_mul_index])
  have d : U.subgroupOf R = W.subgroupOf R := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hU).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hW).toEquiv,ce]
  have uw : U = W := by
    ext x
    constructor
    · intro hx
      exact (show (⟨x,hU hx⟩ : R) ∈ W.subgroupOf R from d ▸
        (show (⟨x,hU hx⟩ : R) ∈ U.subgroupOf R from hx))
    · intro hx
      exact (show (⟨x,hW hx⟩ : R) ∈ U.subgroupOf R from d.symm ▸
        (show (⟨x,hW hx⟩ : R) ∈ W.subgroupOf R from hx))
  subst W
  rw [sq,mul_smul,canonical_diagonal,e,← f,smul_inv_smul]

end TwistedGradedVec
end CatLib
