/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:09:38 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CharacterProducts
public import CatLib.FusionCategory.Pointed.DualUnitProducts

/-! # The mixed commutator on the two stabilizers -/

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

theorem character_iso (b : s.projection.ker) :
    ∃ χ : P.H →* kˣ, s.extension.inl χ = s.dualGroupEquiv b.val ∧
      Nonempty (s.rep b.val ≅ Bimodule.regularTwist (F χ)) := by
  have m : s.dualGroupEquiv b.val ∈ s.extension.inl.range := by
    rw [s.extension.range_inl_eq_ker_rightHom]
    exact b.property
  obtain ⟨χ,e⟩ := m
  exact ⟨χ,e,toSkeleton_eq_toSkeleton_iff.mp
    ((s.degree b.val).trans (congrArg Units.val e.symm))⟩

/-- On a kernel class labelled by χ, the ratio of the two products is
a constant times the inverse character. -/
theorem commutator (n : IsNormalizedAssociator ω) (b : s.projection.ker)
    (χ : P.H →* kˣ) (j : s.rep b.val ≅ Bimodule.regularTwist (F χ)) :
    ∃ c : kˣ, ∀ a : P.H,
      s.fiber.val b.val 1 1 a.val / s.fiber.val 1 a.val b.val 1 * χ a = c := by
  let i : s.rep 1 ≅ 𝟙_ D := s.dualCategorification.groupRingUnitIso
  obtain ⟨r,hr⟩ := s.product_right i j
  obtain ⟨l,hl⟩ := s.product_left i j
  refine ⟨r/l,fun a => ?_⟩
  have hb : π (1 : G) = s.projection b.val := (map_one _).trans
    (show s.projection b.val = 1 from b.property).symm
  have ha : π a.val = s.projection 1 :=
    ((QuotientGroup.eq_one_iff a.val).mpr a.property).trans (map_one _).symm
  let v := s.generators.v
  let x : basis h 1 ⟶ (A).X := v b.val 1 ≫ j.hom.hom
  let y : basis h a.val ⟶ (A).X := v 1 a.val ≫ i.hom.hom
  let z : basis h a.val ⟶ (A).X := v b.val a.val ≫ j.hom.hom
  have nz : z ≠ 0 := by
    let : IsIso j.hom.hom := show IsIso ((Bimod.forget (A) (B := A)).map j.hom) from inferInstance
    intro hz
    apply s.generators.nz b.val a.val (ha.trans ((map_one _).trans (show s.projection b.val = 1 from b.property).symm))
    exact (cancel_mono j.hom.hom).mp (hz.trans zero_comp.symm)
  have R := congrArg (· ≫ j.hom.hom) (s.generators.coeff_spec hb ha (mul_one _) (one_mul _))
  have L := congrArg (· ≫ j.hom.hom) (s.generators.coeff_spec ha hb (one_mul _) (mul_one _))
  rw [Category.assoc,Category.assoc,hr,Linear.comp_smul,Linear.comp_smul,
    tensorHom_comp_tensorHom_assoc,Linear.smul_comp] at R
  rw [Category.assoc,Category.assoc,hl,Linear.comp_smul,Linear.comp_smul,
    tensorHom_comp_tensorHom_assoc,Linear.smul_comp] at L
  let w := vertex h 1 a.val (one_mul _) ≫ (x ⊗ₘ y) ≫ (Bimodule.regularTwist (F χ)).actRight
  change (r : k) • w = (s.fiber.val b.val 1 1 a.val : k) • z at R
  rw [character_actions n χ a x y] at L
  change (l : k) • (χ a : k) • w = (s.fiber.val 1 a.val b.val 1 : k) • z at L
  rw [div_mul_eq_mul_div,div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  apply smul_left_injective k nz
  simp only [Units.val_mul,mul_smul]
  rw [smul_comm (χ a : k) (l : k),smul_comm _ (l : k),smul_comm _ (χ a : k),← L,← R]
  simp only [smul_smul,mul_comm,mul_left_comm]

end CatLib.TwistedGradedVec.SubgroupDatum.Admissible
