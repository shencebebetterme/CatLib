/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:32:37 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber
public import CatLib.FusionCategory.Sphericalization.SignedCharacterProjector
public import CatLib.FusionCategory.Dimension.CharacterDNumber

/-! # Ordinary and signed character codegrees in the sphericalization

Both types of one-dimensional character have twice their original formal
codegree upstairs. Central induction therefore gives the integral quotient
by their original codegree downstairs. The dual on the second factor
allows nonreal character values.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CategoryTheory.Limits FusionCenter CharacterProjector BalancedCover
attribute [local instance] monoidal abelian coverRigid forgetMonoidal coverMonoidalPreadditive coverFusion coverFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

section
variable (C)

/-- The ring homomorphism induced by forgetting the lift. -/
def forgetGrothendieckRing : GrothendieckRing (Cover C) →+* GrothendieckRing C := by
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison (C := C)))
  obtain ⟨hl,hc⟩ := forgetExact C
  exact ModularDimension.pullCharacter F (RingHom.id _)

@[simp] theorem forgetGrothendieckRing_of (A : Cover C) :
    forgetGrothendieckRing C (GrothendieckRing.of A) = GrothendieckRing.of A.obj := by
  unfold forgetGrothendieckRing
  exact GrothendieckRing.lift_of ..

/-- Every downstairs class lifts to an integral linear combination of positive lifts. -/
theorem forgetGrothendieckRing_surjective : Function.Surjective (forgetGrothendieckRing C) := by
  intro x
  let B := simpleBasis (C:=C) ℂ
  refine ⟨∑ i, B.repr x i • GrothendieckRing.of (positive C i),?_⟩
  simpa only [map_sum,map_zsmul,forgetGrothendieckRing_of,B,simpleBasis_apply,positive] using
    (show ∑ i, B.repr x i • B i = x from B.sum_repr x)

end

/-- The dual trace pairing doubles for a row with fixed sector signs on the two lifts. -/
theorem characterCodegree_of_sectorValues [Fintype (SimpleClass (Cover C))]
    (ρ : GrothendieckRing (Cover C) →+* ℂ) (d : SimpleClass C → ℂ)
    (ε : Bool → ℂ) (invol : ∀ b, ε b ^ 2 = 1)
    (row : ∀ b i, ρ (GrothendieckRing.of (signedObject C b i)) = ε b * d i) :
    dualCodegree ρ = 2 * ∑ i, d i * d (fusionDualClass ℂ i) := by
  let e := simpleClasses C
  have term (b : Bool) (i : SimpleClass C) :
      ρ (GrothendieckRing.of (e (b,i)).rep) * ρ (GrothendieckRing.of ((e (b,i)).repᘁ : Cover C)) =
        d i * d (fusionDualClass ℂ i) := by
    let g := (dualIso (signedObjectIso C b i)).symm ≪≫ (signedObjectDual C b i).symm
    rw [GrothendieckRing.of_iso (signedObjectIso C b i), GrothendieckRing.of_iso g, row, row]
    calc
      _ = ε b ^ 2 * (d i * d (fusionDualClass ℂ i)) := by ring
      _ = _ := by rw [invol,one_mul]
  unfold dualCodegree
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [term, two_mul]

/-- Pullback of an ordinary character leaves its simple values unchanged
on both lifts, and doubles its formal codegree. -/
theorem ordinaryCodegree_pullback [Fintype (SimpleClass (Cover C))] (χ : GrothendieckRing C →+* ℂ) :
    dualCodegree (χ.comp (forgetGrothendieckRing C)) = 2 * dualCodegree χ := by
  let ρ := χ.comp (forgetGrothendieckRing C)
  have val (X : Cover C) : ρ (GrothendieckRing.of X) = χ (GrothendieckRing.of X.obj) :=
    congrArg χ (forgetGrothendieckRing_of C X)
  let d (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  have row (b : Bool) (i : SimpleClass C) : ρ (GrothendieckRing.of (signedObject C b i)) = 1*d i := by
    rw [val,one_mul]
    cases b <;> rfl
  have dual (i : SimpleClass C) : d (fusionDualClass ℂ i) = χ (GrothendieckRing.of (i.repᘁ : C)) := by
    let g : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := fusionDualClassRepIso ℂ _
    exact congrArg χ (GrothendieckRing.of_iso g)
  exact (characterCodegree_of_sectorValues ρ d (fun _ => 1) (by simp) row).trans (by simp only [dual,dualCodegree,d])

/-- Every ordinary character lifts with twice its formal codegree. -/
theorem ordinaryCodegree_lift [Fintype (SimpleClass (Cover C))] (χ : GrothendieckRing C →+* ℂ) :
    ∃ ρ : GrothendieckRing (Cover C) →+* ℂ, dualCodegree ρ = 2 * dualCodegree χ :=
  ⟨_,ordinaryCodegree_pullback χ⟩

/-- A signed character lifts with the prescribed sign on each summand. -/
theorem signedCodegree_lift [Fintype (SimpleClass (Cover C))] (d : SimpleClass C → ℂ)
    (hu : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ l, (signedCoefficient C i j l : ℂ)*d l) :
    ∃ ρ : GrothendieckRing (Cover C) →+* ℂ, dualCodegree ρ = 2 * ∑ i, d i*d (fusionDualClass ℂ i) := by
  obtain ⟨ρ,val⟩ := character_of_signed_table C d hu prod
  exact ⟨ρ,characterCodegree_of_sectorValues ρ d SphericalCover.signScalar (fun b => by cases b <;> norm_num [SphericalCover.signScalar]) val⟩

/-- The integral quotient descends from any doubled character codegree upstairs. -/
theorem intrinsicDimension_div_codegree [Fintype (SimpleClass (Cover C))]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) {h : ℂ}
    (lift : ∃ ρ : GrothendieckRing (Cover C) →+* ℂ, dualCodegree ρ = 2*h) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s/h) := by
  by_cases zero : h=0
  · simpa only [zero, div_zero] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))
  obtain ⟨ρ,eq⟩ := lift
  have nz : dualCodegree ρ ≠ 0 := eq ▸ mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) zero
  obtain ⟨Y,hY⟩ := dual_quotient_is_dimension (coverPivotal C) (coverPivotal_spherical C) ρ nz
  rw [globalPivotalDimension_twice C (coverPivotal C) (coverPivotal_dimension C) s, eq,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)] at hY
  exact hY ▸ pivotalDimension_isIntegral ℂ (coverPivotal C) Y

theorem intrinsicDimension_div_ordinaryCodegree
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (χ : GrothendieckRing C →+* ℂ) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / dualCodegree χ) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  exact intrinsicDimension_div_codegree s (ordinaryCodegree_lift χ)

theorem intrinsicDimension_div_signedCodegree
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (d : SimpleClass C → ℂ)
    (hu : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ l, (signedCoefficient C i j l : ℂ)*d l) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / ∑ i, d i*d (fusionDualClass ℂ i)) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  exact intrinsicDimension_div_codegree s (signedCodegree_lift d hu prod)

/-- Cancellation of the doubled codegree for an integral sector value. -/
theorem dNumber_of_codegree_lift [Fintype (SimpleClass (Cover C))]
    {h : ℂ} (int : IsIntegral ℤ h)
    (lift : ∃ ρ : GrothendieckRing (Cover C) →+* ℂ, dualCodegree ρ = 2*h) :
    IsDNumber h := by
  obtain ⟨ρ,eq⟩ := lift
  have out := spherical_dualCodegree_isDNumber (coverPivotal C) (coverPivotal_spherical C) ρ
  have ratios := (isDNumber_iff_integral_ratios out.choose).mp out
  apply (isDNumber_iff_integral_ratios int).mpr
  intro σ
  simpa only [eq, map_mul, map_ofNat, mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using ratios σ

/-- Ordinary one-dimensional character codegrees are d-numbers in every
complex fusion category, before choosing a spherical structure on it. -/
theorem ordinaryCodegree_isDNumber (χ : GrothendieckRing C →+* ℂ) : IsDNumber (dualCodegree χ) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  apply dNumber_of_codegree_lift (C := C) _ (ordinaryCodegree_lift χ)
  exact IsIntegral.sum _ fun i _ =>
    (grothendieck_character_isIntegral χ _).mul (grothendieck_character_isIntegral χ _)

/-- Signed one-dimensional character codegrees are d-numbers, also
when the row takes nonreal values. -/
theorem signedCodegree_isDNumber (d : SimpleClass C → ℂ) (hu : d (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, d i*d j = ∑ l, (signedCoefficient C i j l : ℂ)*d l) :
    IsDNumber (∑ i, d i*d (fusionDualClass ℂ i)) := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  obtain ⟨ρ,val⟩ := character_of_signed_table C d hu prod
  have int (i : SimpleClass C) : IsIntegral ℤ (d i) := by
    have h := grothendieck_character_isIntegral ρ (GrothendieckRing.of (signedObject C false i))
    simpa [val, SphericalCover.signScalar] using h
  exact dNumber_of_codegree_lift (C := C) (IsIntegral.sum _ fun i _ => (int i).mul (int _))
    (signedCodegree_lift d hu prod)

end CatLib.IntrinsicSphericalization
