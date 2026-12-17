/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:46:36 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Conjugate
public import CatLib.TensorCategory.Extension.TwistedTwo

/-! # Normalizing projective multipliers without changing their class

A constant change of lifts makes a subgroup cocycle unital. We compare
the resulting relation both with conjugacy of pairs and with the actual
second cohomology group for the trivial action on the scalar units.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]
    {H K : Subgroup G} (ψ : H → H → kˣ)

/-- Divide the multiplier by its common value on pairs involving the unit. -/
def normalize (g h : H) : kˣ := (ψ 1 1)⁻¹ * ψ g h

@[simp] theorem normalize_one_one : normalize ψ 1 1 = 1 := inv_mul_cancel _

@[simp] theorem normalize_of_normalized (h1 : ψ 1 1 = 1) : normalize ψ = ψ := by
  funext g h
  simp [normalize, h1]

variable {ψ} {χ : K → K → kˣ}

/-- Constant rescaling preserves the cocycle equation. -/
theorem normalize_cocycle (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ) :
    IsSubgroupAlgebraCochain (fun _ _ _ => 1) H (normalize ψ) := by
  intro a b c
  simp only [normalize, one_mul, mul_mul_mul_comm (ψ 1 1)⁻¹ (ψ _ _) (ψ 1 1)⁻¹]
  rw [hψ, one_mul]

/-- The constant one-cochain with value `ψ(1,1)` identifies the original
multiplier with its normalized representative. -/
theorem conjugate_normalize (ψ : H → H → kˣ) : Conjugate ψ (normalize ψ) := by
  refine ⟨1, MulEquiv.refl H, fun _ => ψ 1 1, by simp, fun g h => ?_⟩
  change ψ g h * ψ 1 1 = ψ 1 1 * ψ 1 1 * ((ψ 1 1)⁻¹ * ψ g h)
  rw [← mul_assoc, mul_inv_cancel_right, mul_comm]

@[simp] theorem normalize_conjugate_iff :
    Conjugate (normalize ψ) (normalize χ) ↔ Conjugate ψ χ :=
  ⟨fun h => (conjugate_normalize ψ).trans (h.trans (conjugate_normalize χ).symm),
    fun h => (conjugate_normalize ψ).symm.trans (h.trans (conjugate_normalize χ))⟩

/-- A subgroup multiplier is a two-cocycle with trivial action on `kˣ`. -/
theorem cocycle_iff_twistedTwo :
    IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ ↔ IsTwistedTwoCocycle 1 ψ := by
  constructor
  · intro h a b c
    rw [mul_comm, h, one_mul]
    rfl
  · intro h a b c
    rw [mul_comm, h, one_mul]
    rfl

/-- Transport a cocycle to the source of a subgroup isomorphism. -/
theorem pullbackCocycle (hχ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) K χ)
    (e : H ≃* K) :
    IsSubgroupAlgebraCochain (fun _ _ _ => 1) H (fun g h => χ (e g) (e h)) := by
  intro a b c
  simpa only [map_mul] using hχ (e a) (e b) (e c)

section Cohomology
variable {A : Type u} [Group A] {P Q : Subgroup A}
    {φ : P → P → kˣ} {η : Q → Q → kˣ}

/-- The class of a subgroup multiplier in Mathlib's second group cohomology. -/
def cohomologyClass (hφ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P φ) :=
  (cocycle_iff_twistedTwo.mp hφ).cohomologyClass

/-- The scalar change-of-lifts equation is precisely equality of classes in H². -/
theorem cohomologyClass_eq_iff {θ : P → P → kˣ}
    (hφ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P φ)
    (hθ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P θ) :
    cohomologyClass hφ = cohomologyClass hθ ↔
      ∃ a : P → kˣ, ∀ g h, φ g h * a (g * h) = a g * a h * θ g h := by
  rw [cohomologyClass, cohomologyClass, IsTwistedTwoCocycle.cohomologyClass_eq_iff]
  change (∃ a : P → kˣ, ∀ g h, φ g h * a (g * h) = θ g h * (a h * a g)) ↔ _
  simp only [mul_comm]

/-- The explicit normalization preserves the class in H². -/
@[simp] theorem cohomologyClass_normalize
    (hφ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P φ) :
    cohomologyClass (normalize_cocycle hφ) = cohomologyClass hφ := by
  symm
  apply (cohomologyClass_eq_iff _ _).mpr
  refine ⟨fun _ => φ 1 1, fun g h => ?_⟩
  rw [normalize, ← mul_assoc, mul_inv_cancel_right, mul_comm]

/-- The relation used in the quotient of pairs compares the pulled-back
cohomology classes, independently of the chosen representatives. -/
theorem conjugate_iff_cohomologyClass
    (hφ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P φ)
    (hη : IsSubgroupAlgebraCochain (fun _ _ _ => 1) Q η) :
    Conjugate φ η ↔ ∃ (x : A) (e : P ≃* Q),
      (∀ g : P, (e g).val = x * g.val * x⁻¹) ∧
      cohomologyClass hφ = cohomologyClass (pullbackCocycle hη e) := by
  constructor
  · rintro ⟨x, e, a, he, ha⟩
    exact ⟨x, e, he, (cohomologyClass_eq_iff _ _).mpr ⟨a, ha⟩⟩
  · rintro ⟨x, e, he, eq⟩
    obtain ⟨a, ha⟩ := (cohomologyClass_eq_iff _ _).mp eq
    exact ⟨x, e, a, he, ha⟩

/-- Every scalar second cohomology class admits a normalized representative. -/
theorem exists_normalized_of_class (P : Subgroup A)
    (ξ : groupCohomology (twistedCoefficients (1 : P →* MulAut kˣ)) 2) :
    ∃ (φ : P → P → kˣ) (hφ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) P φ),
      φ 1 1 = 1 ∧ cohomologyClass hφ = ξ := by
  obtain ⟨φ, hφ, heq⟩ := exists_twistedTwoCocycle_of_class _ ξ
  let h := cocycle_iff_twistedTwo.mpr hφ
  exact ⟨normalize φ, normalize_cocycle h, normalize_one_one φ,
    (cohomologyClass_normalize h).trans heq⟩

end Cohomology

end CatLib.ProjectiveRep
