/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:08:44 +08:00
-/
module
public import CatLib.Modular.Group.LiftCongruence

public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.Modular.ProjectiveKronecker
public import CatLib.Modular.HopfSeparation
public import CatLib.Modular.ProjectiveCongruenceOver

/-! # Projective congruence for complex modular categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix CongruenceProjection
open scoped Classical MatrixGroups ComplexConjugate Kronecker
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [RigidCategory A]
    [Abelian A] [Linear ℂ A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]
    [fl : Fintype (SimpleClass A)] (r : RibbonStructure A) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass A
local notation "GL₁" => GL L ℂ
local notation "N" => ribbonTwistLevel r

/-- Inverse ribbon twists on simple labels, using the positive Hopf-link convention. -/
def ribbonTranslationGL : GL₁ :=
  letI := FusionCategory.ofExisting ℂ A
  ribbonTranslationGLOver ℂ r

/-- The matrix definition of the level agrees with the level of the
unitary twist operator on the simple labels. -/
theorem orderOf_twistMatrix : orderOf (Matrix.diagonal (twistScalar ℂ r)) = N :=
  orderOf_twistMatrix_over ℂ r

/-- Changing the proof of invertibility leaves the actual S-generator unchanged. -/
theorem ribbonHopfGL_eq_over :
    letI := FusionCategory.ofExisting ℂ A
    ribbonHopfGL r hm = (isUnit_sMatrix_over ℂ r hm).unit :=
  Units.ext rfl

/-- The projective generators of any complex modular category act through
the finite modular group at the categorical twist level. The Hopf matrix
is unnormalized. No choice of anomaly root occurs in the projective action. -/
theorem exists_ribbon_projective_congruence :
    ∃ ψ : SL(2,ZMod N) →* PGL(L,ℂ),
      ψ (inversion (ZMod N)) = ProjGenLinGroup.mk (ribbonHopfGL r hm) ∧
      ψ (upper 1) = ProjGenLinGroup.mk (ribbonTranslationGL r) := by
  let := FusionCategory.ofExisting ℂ A
  obtain ⟨ψ, hs, ht, _⟩ := exists_ribbon_projective_congruence_over ℂ r hm
  exact ⟨ψ, by rw [ribbonHopfGL_eq_over]; exact hs, ht⟩

/-- The complex specialization of the projective action over the ground field. -/
abbrev ribbonProjectiveRepresentation : SL(2,ℤ) →* PGL(L,ℂ) :=
  letI := FusionCategory.ofExisting ℂ A
  ribbonProjectiveRepresentationOver ℂ r hm

@[simp] theorem ribbonProjectiveRepresentation_S :
    ribbonProjectiveRepresentation r hm ModularGroup.S = ProjGenLinGroup.mk (ribbonHopfGL r hm) := by
  let := FusionCategory.ofExisting ℂ A
  rw [ribbonHopfGL_eq_over]
  exact ribbonProjectiveRepresentationOver_S ℂ r hm

@[simp] theorem ribbonProjectiveRepresentation_T :
    ribbonProjectiveRepresentation r hm ModularGroup.T = ProjGenLinGroup.mk (ribbonTranslationGL r) := by
  let := FusionCategory.ofExisting ℂ A
  exact ribbonProjectiveRepresentationOver_T ℂ r hm

/-- The two categorical generators characterize the projective representation uniquely. -/
theorem ribbonProjectiveRepresentation_unique (ψ : SL(2,ℤ) →* PGL(L,ℂ))
    (hs : ψ ModularGroup.S = ProjGenLinGroup.mk (ribbonHopfGL r hm))
    (ht : ψ ModularGroup.T = ProjGenLinGroup.mk (ribbonTranslationGL r)) :
    ψ = ribbonProjectiveRepresentation r hm := by
  exact ModularGroupPresentation.hom_ext (hs.trans (ribbonProjectiveRepresentation_S r hm).symm)
    (ht.trans (ribbonProjectiveRepresentation_T r hm).symm)

/-- The projective order of translation is the common period of the simple
twists, since the vacuum twist fixes the scalar of a projectively trivial power. -/
theorem projective_translation_pow_eq_one_iff (m : ℕ) :
    (ProjGenLinGroup.mk (ribbonTranslationGL r)) ^ m = 1 ↔ N ∣ m := by
  let := FusionCategory.ofExisting ℂ A
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact (projectiveTranslationOrderOver ℂ r) ▸ Iff.rfl

/-- The principal congruence subgroups in the projective kernel have
exactly the levels divisible by the categorical twist level. -/
theorem ribbon_projective_gamma_le_ker_iff (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (ribbonProjectiveRepresentation r hm).ker ↔ N ∣ m := by
  let := FusionCategory.ofExisting ℂ A
  exact ribbon_projective_gamma_le_ker_iff_over ℂ r hm m

/-- The projective image is finite with order bounded by the size of the finite modular group. -/
theorem ribbon_projective_range_finite :
    Finite (ribbonProjectiveRepresentation r hm).range ∧
      Nat.card (ribbonProjectiveRepresentation r hm).range ≤ Nat.card SL(2,ZMod N) :=
  range_card_le_of_gamma_le_ker _ ((ribbon_projective_gamma_le_ker_iff r hm N).mpr (dvd_refl _))

/-- Every linear lift of the categorical projective generators acts by
a scalar matrix on the principal subgroup at the twist level. -/
theorem ribbon_linearLift_scalar_on_gamma (ρ : SL(2,ℤ) →* GL₁)
    (hs : ProjGenLinGroup.mk (ρ ModularGroup.S) = ProjGenLinGroup.mk (ribbonHopfGL r hm))
    (ht : ProjGenLinGroup.mk (ρ ModularGroup.T) = ProjGenLinGroup.mk (ribbonTranslationGL r))
    {g : SL(2,ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma N) :
    ∃ a : ℂˣ, ρ g = GeneralLinearGroup.scalar L a := by
  have unique := ribbonProjectiveRepresentation_unique r hm (ProjGenLinGroup.mk.comp ρ) hs ht
  have h := (ribbon_projective_gamma_le_ker_iff r hm _).mpr (dvd_refl _) hg
  exact ModularGroup.scalar_of_mem_projective_ker ρ unique h

end CatLib.FusionCenter
