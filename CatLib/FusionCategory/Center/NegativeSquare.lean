/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:33:20 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeIndicator
public import CatLib.FusionCategory.Center.IndicatorInversion
public import CatLib.Modular.GaloisSecond

/-! # The negative central sign has zero second vacuum coefficient

No square of a simple object contains the underlying negative sign.
The inversion formula then kills the entry from the vacuum to the sign
in the second operator. This is the vanishing in Palcoux,
*Grothendieck rings of rank 5*, §5.2, formula (5.2).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.NegativeCentralInvolution
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit Restriction
  CongruenceProjection
open scoped Classical ComplexConjugate MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {p : PivotalStructure C} (hs : p.IsSpherical) (Z : NegativeCentralInvolution p)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ (r)
local notation "S" => centerNormalizedS p (r)
local notation "unit" => (fusionUnitClass (C := Center C) ℂ)
local notation "J" => tensorSimplePerm (obj Z) (square Z)
local notation "ε" => Functor.mapIso (Center.forget C) (square Z)

include hs in
theorem negative_square_hom (i : I) :
    Subsingleton (Z.obj.1 ⟶ tensorPowerObject i.rep 2) := by
  let Y := (i.repᘁ : C)
  let e : (Z.obj.1 ⟶ tensorPowerObject i.rep 2) ≃ (Z.obj.1 ⊗ Y ⟶ i.rep) :=
    (Iso.homCongr (Iso.refl Z.obj.1) (whiskerLeftIso i.rep (ρ_ i.rep))).trans
      ((tensorLeftHomEquiv Z.obj.1 i.rep Y i.rep).symm.trans
        (Iso.homCongr (Z.obj.2.β Y).symm (Iso.refl i.rep)))
  let F := tensorLeft Z.obj.1
  let : F.IsEquivalence := (tensorLeftEquivalenceOfInverse (ε) (ε)).isEquivalence_functor
  let : Simple Y := simple_rightDual ℂ i.rep
  let : Simple (Z.obj.1 ⊗ Y) := simple_obj F Y
  have zero (f : Z.obj.1 ⊗ Y ⟶ i.rep) : f = 0 := by
    by_contra h
    let := isIso_of_hom_simple h
    have E := congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
      (pivotalDimension_iso p (asIso f))
    change pivotalDimension ℂ p (Z.obj.1 ⊗ Y) = pivotalDimension ℂ p i.rep at E
    have d : pivotalDimension ℂ p Y = pivotalDimension ℂ p i.rep :=
      (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
        (pivotalDimension_iso p (fusionDualClassRepIso ℂ i).symm)).trans
        ((pivotalDimension_dual_conj p i).trans (sphericalDimension_real p hs i.rep))
    rw [pivotalDimension_tensor, Z.dimension, d, neg_one_mul] at E
    have nz : pivotalDimension ℂ p i.rep ≠ 0 :=
      simple_quantumDimension_ne_zero ℂ (X:=i.rep) (p.iso.app i.rep)
    exact nz (by linear_combination -(1/2:ℂ)*E)
  exact ⟨fun f g => e.injective ((zero (e f)).trans (zero (e g)).symm)⟩

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

local notation "ht" => centerBraidingTwist_induced p
local notation "ν" => generalizedIndicator p (r) (ht)
local notation "ρ" => centerModularRepresentation p hs (r) (ht)

omit [Fintype (SimpleClass (Center C))] in
theorem negative_square_indicator (i : I) :
    ν (J unit) i.rep 1 (-1) = 0 := by
  let a : (J unit).rep.1 ≅ Z.obj.1 :=
    (Center.forget C).mapIso (tensorSimplePermRep Z.obj Z.square unit ≪≫
      whiskerLeftIso Z.obj (fusionUnitClassRepIso ℂ) ≪≫ ρ_ Z.obj)
  let e := Iso.homCongr a (Iso.refl (tensorPowerObject i.rep 2))
  let := Z.negative_square_hom hs i
  let : Subsingleton ((J unit).rep.1 ⟶ tensorPowerObject i.rep 2) := e.injective.subsingleton
  unfold generalizedIndicator
  have eq : (generalizedRotationUnit p (r) (ht) (J unit) i.rep 1 ^ (-1:ℤ)).val = 0 := by
    ext
    exact Subsingleton.elim _ _
  rw [eq, map_zero]

theorem negative_square_center (i : I) :
    ∑ b : L, S (J unit) b * ((Module.finrank ℂ (b.rep.1 ⟶ i.rep):ℂ) * (T b)⁻¹^2) = 0 := by
  have h := centerIndicator_positive_inversion p hs (r) (ht) i.rep 0 1 (basisVector (J unit))
  have entry (b : L) : ρ ModularGroup.S (basisVector (J unit)) b = S (J unit) b :=
    (exists_center_modular_representation p hs (r) (ht)).choose_spec.1 (J unit) b
  simp only [centerIndicator, entry, generalizedIndicator_degree_one] at h
  simpa [basisVector, Z.negative_square_indicator hs] using h

variable {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N:=N)
      (fun i => (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) i)⁻¹)
      (centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs)))
local notation "ζ" => ZMod.stdAddChar (1:ZMod N)
local notation "s" => inversion (ZMod N)

omit [NeZero N] in
theorem second_negative :
    M.second (basisVector unit) (J unit) = 0 := by
  rw [M.second_swap (fun i j => congrArg (· / _) (sMatrix_swap (r) i j)), M.second_coord]
  let d (i : I) := pivotalDimension ℂ p i.rep
  let dim := ∑ i : I, d i ^ 2
  have vac (b : L) : S b unit =
      ∑ i : I, (Module.finrank ℂ (b.rep.1 ⟶ i.rep):ℂ) * d i / dim := by
    rw [show S b unit = S unit b from congrArg (· / _) (sMatrix_swap (r) b unit)]
    simp only [vacuum_entry, centerDimension_eq_pivotalDimension p (r) (ht)]
    rw [pivotalDimension_sum_simples ℂ p b.rep.1, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [simple_hom_finrank_swap ℂ i.rep b.rep.1]
  simp_rw [vac, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (∑ b : L, S (J unit) b * ((Module.finrank ℂ (b.rep.1 ⟶ i.rep):ℂ) *
        (T b)⁻¹^2)) * (d i / dim) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = 0 := by rw [Z.negative_square_center hs, zero_mul]

end CatLib.FusionCenter.NegativeCentralInvolution
