/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:14:45 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DualPairing
public import CatLib.FusionCategory.Pointed.DualStabilizer
public import CatLib.Models.GradedVec.Twist.Cohomology

/-! # Naidu’s crossed product and associator for the pointed dual -/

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
set_option synthInstance.maxHeartbeats 90000
variable [P.H.Normal]
local notation "π" => QuotientGroup.mk' P.H
variable (n : IsNormalizedAssociator ω) (u : Naidu.Section (QuotientGroup.mk' P.H))
  {θ : s.dualGroup → s.dualGroup → s.dualGroup → kˣ} {t : s.dualGroup → s.dualGroup → kˣ}
  (l : IsNormalizedAssociator θ) (e : IsAssociatorGauge s.dualAssociator θ t)
set_option backward.isDefEq.respectTransparency false

private theorem rescale {V : Type*} [CommGroup V] {p a b c r : V} (z : V)
    (h : p * c = r * a * b) : (p * 1 / z)⁻¹ * r * (a/z) * (b/z) = c/z := by
  rw [mul_one,inv_div,div_mul_eq_mul_div,div_mul_div_comm,div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul]
  calc
    _ = z * (r * a * b) * z := by ac_rfl
    _ = _ := by rw [← h]; ac_rfl

/-- The restriction of μ to H is cohomologous to the inverse of the
subgroup multiplication cochain, as dictated by δμ = ω. -/
theorem coset_restriction : ∃ d : P.H → kˣ, ∀ a b : P.H,
    (s.cosetData n u l e).μ 1 a.val b.val * P.ψ a b * d a * d b = d (a*b) := by
  obtain ⟨r,hr⟩ := s.stabilizer_product
  refine ⟨fun a => r a / t 1 1,fun a b => ?_⟩
  let f := (subgroupEquiv (P := P)).symm
  change (s.cosetData n u l e).μ 1 (f a).val (f b).val * _ * _ * _ = _
  rw [cosetData,Fiber.subgroup]
  exact rescale (t 1 1) (hr a b)

variable (v : Naidu.Section s.projection)

/-- Naidu (21)–(22) for the labels of the actual dual. -/
def cosetLabels : s.dualGroup ≃ ((π).ker →* kˣ) × (G ⧸ P.H) :=
  (s.cosetData n u l e).coordinates u v (s.pairing_bijective n u l e)

theorem cosetLabels_mul (b c : s.dualGroup) :
    s.cosetLabels n u l e v (b*c) = (s.cosetData n u l e).multiply u v
      (s.cosetLabels n u l e v b) (s.cosetLabels n u l e v c) :=
  (s.cosetData n u l e).coordinates_mul u v (s.pairing_bijective n u l e) b c

variable (hθ : IsAssociatorCocycle θ)

theorem coset_class : s.dualAssociator_cocycle.cohomologyClass =
    ((s.cosetData n u l e).varpi_cocycle u v hθ).cohomologyClass :=
  ((s.dualAssociator_cocycle.cohomologyClass_eq_iff hθ).mpr ⟨t,e⟩).trans
    ((hθ.cohomologyClass_eq_iff _).mpr ⟨_,(s.cosetData n u l e).varpi_gauge u v⟩)

/-- Theorem 4.9 with the explicit cocycle (24) on the labels (21). -/
theorem coset_equivalence :
    ∃ E : TwistedGradedVec ((s.cosetData n u l e).varpi u v)
        ((s.cosetData n u l e).varpi_cocycle u v hθ) ≌ D, E.functor.Linear k ∧
      Nonempty E.functor.Monoidal := by
  obtain ⟨E,⟨m⟩,lin⟩ := equivalent_of_cohomologyClass_eq _ _ (s.coset_class n u l e v hθ).symm
  obtain ⟨F,fl,⟨fm⟩,_⟩ := s.dual_equivalence
  exact ⟨E.trans F,inferInstanceAs ((E.functor ⋙ F.functor).Linear k),⟨inferInstance⟩⟩

end CatLib.TwistedGradedVec.SubgroupDatum.Admissible
