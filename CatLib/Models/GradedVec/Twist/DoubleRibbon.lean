/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:09:44 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleFusion
public import CatLib.FusionCategory.Pointed.Spherical
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Center.DimensionComparison

/-! # Quantum dimensions of twisted-double representations

Use the spherical structure of Vec_G^ω with dimension one on each line.
The center has its induced modular ribbon structure. We evaluate the ribbon
trace on the image of a right module under the explicit braided equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
variable {G k : Type} [Field k] [IsAlgClosed k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω)

namespace TwistedGradedVec

/-- The pointed spherical normalization d(k_g) = 1 exists for every twist ω. -/
theorem exists_normalized_pivot :
    ∃ p : PivotalStructure (TwistedGradedVec ω h), p.IsSpherical ∧
      ∀ (X : TwistedGradedVec ω h) [Simple X], pivotalDimension k p X = 1 := by
  let := Fintype.ofEquiv G (degreeClasses h)
  exact pointed_spherical_over k (pointed ω h)

/-- The normalized spherical pivot on Vec_G^ω, characterized by d(k_g) = 1. -/
def normalizedPivot : PivotalStructure (TwistedGradedVec ω h) :=
  (exists_normalized_pivot h).choose

theorem normalizedPivot_spherical : (normalizedPivot h).IsSpherical :=
  (exists_normalized_pivot h).choose_spec.1

theorem normalizedPivot_simple (X : TwistedGradedVec ω h) [Simple X] :
    pivotalDimension k (normalizedPivot h) X = 1 :=
  (exists_normalized_pivot h).choose_spec.2 X

/-- The sum of squared dimensions of the lines is the group order. -/
theorem normalizedPivot_sum_sq [Fintype (SimpleClass (TwistedGradedVec ω h))] :
    ∑ i : SimpleClass (TwistedGradedVec ω h), pivotalDimension k (normalizedPivot h) i.rep ^ 2 =
      (Fintype.card G : k) := by
  simp only [normalizedPivot_simple, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Fintype.card_congr (degreeClasses h).symm]

/-- Pivotal dimension counts the homogeneous basis vectors, d(V) = ∑_g dim V_g. -/
theorem pivotalDimension_eq_sum (V : TwistedGradedVec ω h) :
    pivotalDimension k (normalizedPivot h) V =
      ∑ g : G, (Module.finrank k (V.obj.obj ⟨g⟩) : k) := by
  let := Fintype.ofEquiv G (degreeClasses h)
  rw [pivotalDimension_sum_simples, ← (degreeClasses h).sum_comp]
  apply Finset.sum_congr rfl
  intro g _
  rw [degree_multiplicity, normalizedPivot_simple, mul_one]

variable [CharZero k]

/-- The spherical center ribbon on Z(Vec_G^ω) for the normalization d(k_g) = 1. -/
def centerRibbon : RibbonStructure (Center (TwistedGradedVec ω h)) :=
  ribbonCenterOfSpherical k (normalizedPivot h) (normalizedPivot_spherical h)

attribute [local instance] fusionCategory_center

/-- The S-matrix of this ribbon has nonzero determinant. -/
theorem centerRibbon_modular : (centerRibbon h).IsModular k :=
  centerRibbon_isModular_over k (normalizedPivot h) (normalizedPivot_spherical h)

/-- The quantum dimension in the center is the sum of the dimensions of the fluxes. -/
theorem centerDimension_eq_sum (Z : Center (TwistedGradedVec ω h)) :
    ribbonTrace k (centerRibbon h) Z (𝟙 Z) =
      ∑ g : G, (Module.finrank k (Z.1.obj.obj ⟨g⟩) : k) :=
  (centerDimension_eq_pivotalDimension_over k (normalizedPivot h) (centerRibbon h)
    (centerBraidingTwist_induced _) Z).trans (pivotalDimension_eq_sum h _)

end TwistedGradedVec

namespace TwistedDouble
open TwistedGradedVec
variable [CharZero k]
attribute [local instance] fusionCategory_center
variable (n : IsNormalizedAssociator ω)

/-- The quantum dimension of M is the ribbon trace of id on its central graded space. -/
def quantumDim (M : Rep h n) : k :=
  let Z := (braidedCenterEquivalence h n).inverse.obj M
  ribbonTrace k (centerRibbon h) Z (𝟙 Z)

/-- The spherical and ordinary dimensions agree for every representation of D^ω(G). -/
theorem quantumDim_eq_finrank (M : Rep h n) :
    quantumDim h n M = (Module.finrank k (underlying h n M) : k) := by
  unfold quantumDim
  rw [centerDimension_eq_sum, finrank_eq_sum_flux (moduleRepresentation h n (asRightModule M)),
    Nat.cast_sum]
  rfl

/-- The quantum dimension of the simple labelled by ([g],π) is |[g]| dim π. -/
theorem quantumDim_simpleModule {g : G} (P : ProjectiveIrrep (centralizerMultiplier ω g)) :
    quantumDim h n (simpleModule h n P) =
      (Nat.card (conjugatesOf g) : k) * Module.finrank k P.space := by
  have := P.irreducible.1
  rw [quantumDim_eq_finrank]
  exact (congrArg (Nat.cast : ℕ → k) ((ConjugacySection.choose g).finrank_induced P.action h n)).trans
    (Nat.cast_mul _ _)

end TwistedDouble
end CatLib
