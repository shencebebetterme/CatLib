/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:07:43 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DualGenerators

/-! # The scalar ambiguity in the two unit products of the dual -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum.Admissible
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra Subgroup
open GroupTheoreticalCategory TwoCategory.Pointed Naidu
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P : SubgroupDatum h}
local notation "T" => TwistedGradedVec ω h
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "N" => normalizer (P.H : Set G)
variable [IsAlgClosed k] [CharZero k] (s : P.Admissible)
set_option backward.isDefEq.respectTransparency false

theorem product_comparison {b c d : s.dualGroup} (p : b*c = d)
    {Y : D} (j : s.rep d ≅ Y) (f : s.rep b ⊗ s.rep c ≅ Y) :
    ∃ r : kˣ, s.product b c p ≫ j.hom.hom = (r : k) •
      (Bimodule.tensorProjection (s.rep b) (s.rep c) ≫ f.hom.hom) := by
  let l := (s.dualCategorification.productBasis b c p).symm ≪≫ j
  let : Simple (s.rep d) := by unfold rep Categorification.productRep; infer_instance
  let : Simple Y := Simple.of_iso j.symm
  obtain ⟨r,hr⟩ := exists_unit_smul_id (split_of_isAlgClosed (D) k Y) (f.symm ≪≫ l)
  have e : l.hom = (r : k) • f.hom := by
    apply (cancel_epi f.inv).mp
    rw [Linear.comp_smul,Iso.inv_hom_id]
    exact hr
  have w := (congrArg Bimod.Hom.hom e).trans (smul_carrier (P := P) _ _)
  refine ⟨r,?_⟩
  rw [product,Category.assoc,← Linear.comp_smul]
  exact congrArg (Bimodule.tensorProjection (s.rep b) (s.rep c) ≫ ·) w

theorem product_right {b : s.dualGroup} (i : s.rep 1 ≅ 𝟙_ D)
    {Y : D} (j : s.rep b ≅ Y) :
    ∃ r : kˣ, s.product b 1 (mul_one _) ≫ j.hom.hom = (r : k) •
      ((j.hom.hom ⊗ₘ i.hom.hom) ≫ Y.actRight) := by
  obtain ⟨r,hr⟩ := s.product_comparison (mul_one b) j ((j ⊗ᵢ i) ≪≫ ρ_ Y)
  refine ⟨r,hr.trans ?_⟩
  change (r : k) • (_ ≫ (j.hom ⊗ₘ i.hom).hom ≫ (ρ_ Y).hom.hom) = _
  rw [Bimodule.tensorProjection_natural_assoc]
  change (r : k) • (_ ≫ coequalizer.π _ _ ≫ coequalizer.desc _ _) = _
  rw [coequalizer.π_desc]

theorem product_left {b : s.dualGroup} (i : s.rep 1 ≅ 𝟙_ D)
    {Y : D} (j : s.rep b ≅ Y) :
    ∃ r : kˣ, s.product 1 b (one_mul _) ≫ j.hom.hom = (r : k) •
      ((i.hom.hom ⊗ₘ j.hom.hom) ≫ Y.actLeft) := by
  obtain ⟨r,hr⟩ := s.product_comparison (one_mul b) j ((i ⊗ᵢ j) ≪≫ λ_ Y)
  refine ⟨r,hr.trans ?_⟩
  change (r : k) • (_ ≫ (i.hom ⊗ₘ j.hom).hom ≫ (λ_ Y).hom.hom) = _
  rw [Bimodule.tensorProjection_natural_assoc]
  change (r : k) • (_ ≫ coequalizer.π _ _ ≫ coequalizer.desc _ _) = _
  rw [coequalizer.π_desc]

end CatLib.TwistedGradedVec.SubgroupDatum.Admissible
