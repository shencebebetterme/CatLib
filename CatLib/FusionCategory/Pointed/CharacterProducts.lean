/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:07:07 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BimoduleGenerators
public import CatLib.FusionCategory.Pointed.CharacterKernel

/-! # The two actions on the unit line of a character twist -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra TwoCategory.Pointed
open MonObj Bimodule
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
local notation "F" => characterEnd H (Set.toFinite _) hω ψ hψ
local notation "U" => Iso.hom (TwistedGradedVec.lineUnitIso ω hω)
set_option backward.isDefEq.respectTransparency false

theorem character_eigen (χ : H →* kˣ) (a : H) (y : L a.val ⟶ (Alg).X) :
    y ≫ (F χ).hom = (χ a : k) • y := by
  apply (GradedVec.fromLineLinearEquiv (Alg).X a.val).injective
  rw [map_smul]
  funext p
  change (F χ).hom.hom.app ⟨a.val⟩ _ ⟨a.property⟩ =
    (χ a : k) * (y.hom.app _ (GradedVec.lineVector a.val)) ⟨a.property⟩
  erw [apply_lineScalar H (Set.toFinite _) (F χ).hom.hom a, lineScalar_characterEnd]
  rfl

theorem algebra_line_unit (x : L 1 ⟶ (Alg).X) : ∃ z : k, x = z • ((U) ≫ η[(Alg).X]) := by
  have d := (hasDegree_unit (hω := hω) (hψ := hψ) 1).mpr H.one_mem
  have dim : Module.finrank k (L 1 ⟶ (Alg).X) = 1 := d.line_rank isTensorInvertible_unit
  have nz : (U) ≫ η[(Alg).X] ≠ 0 := by
    intro e
    have z : η[(Alg).X] = 0 := (cancel_epi (U)).mp (e.trans Limits.comp_zero.symm)
    have l := MonObj.one_mul (X := (Alg).X)
    rw [z,MonoidalPreadditive.zero_whiskerRight,zero_comp] at l
    have q := IsZero.of_epi_eq_zero _ l.symm
    let : Nontrivial (L 1 ⟶ (Alg).X) := Module.nontrivial_of_finrank_pos (by rw [dim]; exact Nat.one_pos)
    obtain ⟨a,b,h⟩ := exists_pair_ne (L 1 ⟶ (Alg).X)
    exact h (q.eq_of_tgt _ _)
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).mp dim x
  exact ⟨z,hz.symm⟩

omit [Finite G] in
theorem unit_actions (n : IsNormalizedAssociator ω) (B : Mon T) (y : L g ⟶ B.X) :
    vertex hω g 1 (mul_one _) ≫ (y ⊗ₘ ((U) ≫ η[B.X])) ≫ μ[B.X] =
      vertex hω 1 g (one_mul _) ≫ (((U) ≫ η[B.X]) ⊗ₘ y) ≫ μ[B.X] := by
  have hl := vertex_left hω g
  have hr := vertex_right hω g
  rw [n.left,Units.val_one,one_smul] at hl
  rw [n.right,inv_one,Units.val_one,one_smul] at hr
  rw [tensorHom_def',MonoidalCategory.tensorHom_def _ y]
  simp only [whiskerLeft_comp,comp_whiskerRight,Category.assoc]
  rw [whisker_exchange_assoc y η[B.X],MonObj.mul_one,rightUnitor_naturality,
    ← whisker_exchange_assoc η[B.X] y,MonObj.one_mul,leftUnitor_naturality,
    ← Category.assoc (vertex hω g 1 _),← hr,← Category.assoc (vertex hω 1 g _),← hl,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id_assoc]

theorem character_actions (n : IsNormalizedAssociator ω) (χ : H →* kˣ) (a : H)
    (x : L 1 ⟶ (Alg).X) (y : L a.val ⟶ (Alg).X) :
    vertex hω a.val 1 (mul_one _) ≫ (y ⊗ₘ x) ≫ (regularTwist (F χ)).actLeft =
      (χ a : k) • (vertex hω 1 a.val (one_mul _) ≫ (x ⊗ₘ y) ≫ (regularTwist (F χ)).actRight) := by
  rw [regularTwist_left,tensorHom_comp_whiskerRight_assoc,character_eigen]
  change _ = _ • (_ ≫ _ ≫ μ[(Alg).X])
  obtain ⟨z,rfl⟩ := algebra_line_unit x
  have eq := unit_actions n (Alg) y
  rw [tensorHom_def',MonoidalCategory.tensorHom_def _ y] at eq ⊢
  simp only [MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul,eq]

end CatLib.GroupTheoreticalCategory
