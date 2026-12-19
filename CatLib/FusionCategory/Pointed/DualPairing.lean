/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:11:04 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DualCommutator

/-! # The character pairing of a pointed dual is perfect -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum.Admissible
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra Subgroup
open GroupTheoreticalCategory TwoCategory.Pointed Naidu
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 850000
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
set_option synthInstance.maxHeartbeats 30000
variable [P.H.Normal]
local notation "π" => QuotientGroup.mk' P.H
variable (n : IsNormalizedAssociator ω) (u : Naidu.Section (QuotientGroup.mk' P.H))
  {θ : s.dualGroup → s.dualGroup → s.dualGroup → kˣ} {t : s.dualGroup → s.dualGroup → kˣ}
  (l : IsNormalizedAssociator θ) (e : IsAssociatorGauge s.dualAssociator θ t)
set_option backward.isDefEq.respectTransparency false

/-- The cochains on the quotient, using a normalized representative of
the associator extracted from the dual. -/
def cosetData : Data (π) s.projection ω θ :=
  (s.fiber.gauge (ω' := ω) (r := fun _ _ => 1) (by intro a b c; simp [associatorCoboundary]) e).data u h n l

def subgroupEquiv : (π).ker ≃* P.H :=
  MulEquiv.subgroupCongr (QuotientGroup.ker_mk' P.H)

private theorem ratio {V : Type*} [CommGroup V] (a b c d z : V) :
    a/b / (c/d) * z = a/c * z * (d/b) := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,mul_comm,mul_left_comm]

theorem pairing_character (b : s.projection.ker) (χ : P.H →* kˣ)
    (hb : s.extension.inl χ = s.dualGroupEquiv b.val) (a : (π).ker) :
    (s.cosetData n u l e).pairing b a = (χ (subgroupEquiv (P := P) a))⁻¹ := by
  obtain ⟨j⟩ := toSkeleton_eq_toSkeleton_iff.mp
    (show toSkeleton (s.rep b.val) = toSkeleton (show D from Bimodule.regularTwist (F χ)) from
      (s.degree b.val).trans (congrArg Units.val hb.symm))
  obtain ⟨c,hc⟩ := s.commutator n b χ j
  have d (x : (π).ker) :
      (s.cosetData n u l e).pairing b x * χ (subgroupEquiv (P := P) x) =
        c * (t 1 b.val / t b.val 1) := by
    rw [cosetData,Fiber.pairing]
    simp only [Fiber.gauge,mul_one]
    rw [← hc (subgroupEquiv (P := P) x)]
    change _ = s.fiber.val b.val 1 1 x.val / s.fiber.val 1 x.val b.val 1 *
      χ (subgroupEquiv (P := P) x) * _
    exact ratio _ _ _ _ _
  have p := (d a).trans (d 1).symm
  rw [map_one,map_one,map_one,one_mul] at p
  exact eq_inv_of_mul_eq_one_left p

private theorem perfect {B E K H L V : Type*} [Group B] [Group E] [Group K]
    [Group H] [Group L] [CommGroup V] (S : GroupExtension (H →* V) E K) (a : B ≃* E)
    (f : L ≃* H) (p : (S.rightHom.comp a.toMonoidHom).ker →* (L →* V))
    (eq : ∀ b χ, S.inl χ = a b.val → ∀ x, p b x = (χ (f x))⁻¹) :
    Function.Bijective p := by
  have ex (b : (S.rightHom.comp a.toMonoidHom).ker) : ∃ χ, S.inl χ = a b.val := by
    change a b.val ∈ S.inl.range
    rw [S.range_inl_eq_ker_rightHom]
    exact b.property
  constructor
  · intro b c w
    obtain ⟨χ,hχ⟩ := ex b
    obtain ⟨τ,hτ⟩ := ex c
    have eq' : χ = τ := by
      apply MonoidHom.ext
      intro i
      obtain ⟨x,rfl⟩ := f.surjective i
      have z := DFunLike.congr_fun w x
      rw [eq b χ hχ,eq c τ hτ] at z
      exact inv_injective z
    exact Subtype.ext (a.injective (hχ.symm.trans ((congrArg S.inl eq').trans hτ)))
  intro ρ
  let χ := (ρ⁻¹).comp f.symm.toMonoidHom
  let b := a.symm (S.inl χ)
  have hb : S.inl χ = a b := (a.apply_symm_apply _).symm
  have hb' : a b ∈ S.rightHom.ker := by
    rw [← S.range_inl_eq_ker_rightHom]
    exact ⟨χ,hb⟩
  refine ⟨⟨b,hb'⟩,MonoidHom.ext fun x => ?_⟩
  rw [eq _ χ hb]
  change ((ρ (f.symm (f x)))⁻¹)⁻¹ = _
  rw [f.symm_apply_apply,inv_inv]

/-- Perfectness holds for every choice of section and normalizing cochain. -/
theorem pairing_bijective : Function.Bijective (s.cosetData n u l e).pairing :=
  perfect s.extension s.dualGroupEquiv (subgroupEquiv (P := P)) _ (s.pairing_character n u l e)

end CatLib.TwistedGradedVec.SubgroupDatum.Admissible
