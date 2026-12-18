/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:14:58 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.Morita
public import CatLib.FusionCategory.Pointed.Indicators.SubgroupMultiplicity
public import CatLib.FusionCategory.Pointed.Indicators.TwistPowers
public import CatLib.FusionCategory.Center.LagrangianGrassmannian
public import CatLib.FusionCategory.BimoduleLinear
public import CatLib.FusionCategory.Grading.GaloisGrading
public import CatLib.FusionCategory.Pointed.GroupTheoretical

/-! # The central multiplicity formula for group-theoretical categories -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (T)
local notation "L" => SimpleClass (Z)
set_option quotPrecheck false in
local notation "d" => fun i : L => ribbonTrace ℂ (centerRibbon h) i.rep (𝟙 _)
local notation "t" => twistScalar ℂ (centerRibbon h)
local notation "θ" => doubleTheta ω

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable (P : SubgroupDatum h)
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "N" => (Fintype.card G : ℂ)
local notation "J" => (Fintype.card P.H : ℂ)

open GradedVec.SubgroupAlgebra SubgroupMaps

theorem morita_multiplicity (X : Z) (M : D) :
    let E := (GroupTheoreticalCategory.centerEquivalence h P.H P.ψ P.law).symm
    (Module.finrank ℂ ((E.equiv.functor.obj X).1 ⟶ M) : ℂ) =
      (∑ a : G, ∑ x : P.H, fluxCharacter X a x.val * inverseCharacter (P := P) M a x) / J := by
  let A := P.alg
  let : Simple (RightModules.regular A.X) := simple_regular P.H (Set.toFinite _) P.ψ h P.law
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  let sep := GroupTheoreticalCategory.separable h P.H P.ψ P.law
  let irr := (semisimple_indecomposable h P.H P.ψ P.law).2
  let := bimoduleFusion ℂ A sep irr
  let := bimoduleForgetAdditive ℂ A sep irr
  let := bimoduleForgetLinear ℂ A sep irr
  let u := translationIso ℂ A sep irr X
  exact (congrArg Nat.cast (Linear.homCongr ℂ u (Iso.refl M)).finrank_eq).trans
    (SubgroupMaps.multiplicity (P := P) X M (by exact_mod_cast Fintype.card_ne_zero))

variable [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]

theorem subgroup_pairing :
    ∃ q : PivotalStructure (D), q.IsSpherical ∧ ∀ (M : D) (l : ℕ),
      (N) * LinearMap.trace ℂ _ (cyclicRotationLinear ℂ q (Mᘁ : D) l) =
        ∑ i : L, ((∑ a : G, ∑ x : P.H, fluxCharacter i.rep a x.val *
          inverseCharacter (P := P) M a x) / J) * (t) i ^ (l+1) * (d) i := by
  let := SimpleClass.fintype ℂ (T)
  let E := (GroupTheoreticalCategory.centerEquivalence h P.H P.ψ P.law).symm
  obtain ⟨q,hq,he⟩ := morita_rotation E (normalizedPivot h) (normalizedPivot_spherical h)
    (centerRibbon_positive h)
  refine ⟨q,hq,fun M l => ?_⟩
  have e := he M l
  simp only [normalizedPivot_simple,one_pow,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Fintype.card_congr (degreeClasses h).symm] at e
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (fun z => z * (t) i ^ (l+1) * (d) i) (morita_multiplicity h P i.rep M)

end CatLib.GroupIndicator
