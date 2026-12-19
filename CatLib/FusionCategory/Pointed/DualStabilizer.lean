/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:12:59 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.AlgebraCoordinate
public import CatLib.FusionCategory.Pointed.DualUnitProducts

/-! # The restriction of the multiplication cochain to the subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum.Admissible
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra Subgroup
open GroupTheoreticalCategory TwoCategory.Pointed Naidu
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P : SubgroupDatum h}
local notation "T" => TwistedGradedVec ω h
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "N" => normalizer (P.H : Set G)
variable [IsAlgClosed k] [CharZero k] (s : P.Admissible)
local notation "A" => algebra P.H (Set.toFinite _) P.ψ P.law h
local notation "F" => characterEnd P.H (Set.toFinite _) h P.ψ P.law
set_option synthInstance.maxHeartbeats 90000
variable [P.H.Normal]
local notation "π" => QuotientGroup.mk' P.H
set_option backward.isDefEq.respectTransparency false

theorem stabilizer_product :
    ∃ d : P.H → kˣ, ∀ a b : P.H,
      s.fiber.val 1 a.val 1 b.val * d (a*b) = P.ψ a b * d a * d b := by
  let i : s.rep 1 ≅ 𝟙_ D := s.dualCategorification.groupRingUnitIso
  obtain ⟨r,hr⟩ := s.product_right i i
  let v (a : P.H) : basis h a.val ⟶ (A).X := s.generators.v 1 a.val ≫ i.hom.hom
  have h1 (a : P.H) : π a.val = s.projection 1 :=
    ((QuotientGroup.eq_one_iff a.val).mpr a.property).trans (map_one _).symm
  have nz (a : P.H) : v a ≠ 0 := by
    let : IsIso i.hom.hom := show IsIso ((Bimod.forget (A) (B := A)).map i.hom) from inferInstance
    intro hz
    exact s.generators.nz _ _ (h1 a) ((cancel_mono i.hom.hom).mp (hz.trans zero_comp.symm))
  let w (a : P.H) := Units.mk0 (coordinate (hψ := P.law) a (v a))
    (coordinate_ne_zero (hψ := P.law) a (nz a))
  refine ⟨fun a => r * w a,fun a b => ?_⟩
  have m := congrArg (· ≫ i.hom.hom)
    (s.generators.coeff_spec (h1 a) (h1 b) (mul_one _) rfl)
  rw [Category.assoc,Category.assoc,hr,Linear.comp_smul,Linear.comp_smul,
    tensorHom_comp_tensorHom_assoc,Linear.smul_comp] at m
  change (r : k) • (vertex h a.val b.val rfl ≫ (v a ⊗ₘ v b) ≫ MonObj.mul (X := (A).X)) =
    (s.fiber.val 1 a.val 1 b.val : k) • v (a*b) at m
  have c := congrArg (coordinate (hψ := P.law) (a*b)) m
  rw [coordinate_smul,coordinate_smul,coordinate_product] at c
  have e : s.fiber.val 1 a.val 1 b.val * w (a*b) = r * (P.ψ a b * w a * w b) := Units.ext c.symm
  rw [mul_left_comm _ r,e]
  dsimp only
  ac_rfl

end CatLib.TwistedGradedVec.SubgroupDatum.Admissible
