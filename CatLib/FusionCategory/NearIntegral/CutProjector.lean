/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:13:34 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.InductionCut
public import CatLib.FusionCategory.Dimension.GaloisDimension

/-! # Restricting matrix units of the induced unit to the exceptional block -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
variable {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
variable (p : PivotalStructure C)
set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

include h in
/-- Orthogonality to the exceptional transfer is enough to preserve both blocks. -/
theorem cut_comm (hs : p.IsSpherical) (t : U ⟶ U)
    (z : t ≫ transferEnd ℂ p ρ.rep = 0) :
    cut ρ ≫ t.f = t.f ≫ cut ρ := by
  let B := transferBasis p
  have e : underlyingPivotalTrace ℂ p U (t ≫ transferEnd ℂ p ρ.rep) = 0 := by rw [z,map_zero]
  have pair (j : I) : underlyingPivotalTrace ℂ p U (B j ≫ transferEnd ℂ p ρ.rep) =
      if j = ρ then G else 0 := by
    rw [show B j = _ from transferBasis_apply p j,transferPairing]
    have iff : ρ = fusionDualClass ℂ j ↔ j = ρ := by
      rw [← (fusionDualClass_involutive ℂ).injective.eq_iff,
        fusionDualClass_involutive,show fusionDualClass ℂ ρ = ρ from h.basedRing.selfDual]
      exact eq_comm
    exact if_congr iff (induction_unit_sum_sq p hs) rfl
  rw [← B.sum_repr t,Preadditive.sum_comp,map_sum] at e
  simp only [Linear.smul_comp,map_smul,pair,smul_eq_mul,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true] at e
  have c := (mul_eq_zero.mp e).resolve_right (sphericalGlobalDimension_ne_zero p hs)
  rw [← B.sum_repr t]
  let t' : U ⟶ U := ∑ j : I, B.repr t j • B j
  change cut ρ ≫ (Center.forget C).map t' = (Center.forget C).map t' ≫ cut ρ
  unfold t'
  rw [Functor.map_sum,Preadditive.comp_sum,Preadditive.sum_comp]
  apply sum_congr rfl
  intro j _
  by_cases n : j = ρ
  · subst j
    rw [Functor.map_smul,c,Linear.comp_smul,Linear.smul_comp,zero_smul,zero_smul]
  rw [Functor.map_smul,Linear.comp_smul,Linear.smul_comp,show B j = _ from transferBasis_apply p j]
  exact congrArg (B.repr t j • ·) (h.cut_transfer p n)

def piece {B : Center C} (ρ : I) (s : B ⟶ U) (r : U ⟶ B) : B.1 ⟶ B.1 :=
  s.f ≫ cut ρ ≫ r.f

theorem piece_idem {B : Center C} (s : B ⟶ U) (r : U ⟶ B) (sr : s ≫ r = 𝟙 B)
    (e : cut ρ ≫ (r ≫ s).f = (r ≫ s).f ≫ cut ρ) :
    piece ρ s r ≫ piece ρ s r = piece ρ s r := by
  have sr' : s.f ≫ r.f = 𝟙 B.1 := congrArg (fun t : B ⟶ B => t.f) sr
  rw [Center.comp_f] at e
  unfold piece
  rw [Category.assoc,Category.assoc,← Category.assoc r.f,← Category.assoc (cut ρ),e,
    Category.assoc,← Category.assoc (cut ρ),cut_idem,← Category.assoc,← Category.assoc,← Category.assoc s.f,sr',
    Category.id_comp,Category.assoc]

theorem piece_trace (hs : p.IsSpherical) {B : Center C} (s : B ⟶ U) (r : U ⟶ B)
    (sr : s ≫ r = 𝟙 B) :
    pivotalScalarTrace ℂ p B.1 (piece ρ s r) * G =
      pivotalDimension ℂ p ρ.rep ^ 2 * pivotalDimension ℂ p B.1 := by
  rw [← diagonalTrace_retract p hs ρ s r sr]
  unfold piece cut
  rw [Category.assoc,← Category.assoc,pivotalScalarTrace_cyclic]
  change _ = pivotalScalarTrace ℂ p ((W) ρ) (biproduct.ι (W) ρ ≫ (r.f ≫ s.f) ≫ biproduct.π (W) ρ) * G
  simp only [Category.assoc]

end CatLib.IsNearIntegralAt
