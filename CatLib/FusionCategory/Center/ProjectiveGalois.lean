/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidedPairS
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.Modular.GaloisPermutation
public import CatLib.Modular.HopfSeparation

/-! # Galois symmetry of twist ratios in a modular category

Dong–Lin–Ng, *Congruence property in conformal field theory*, Theorem II(iii)
in projective coordinates. Passing to the center cancels the normalization
of the translation generator. Duality on the second strand handles complex
conjugation without assuming a continuous field automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped ComplexConjugate Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "P" => r.toBraidingTwist.toPivotal
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r

section Pairs
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (u : RibbonStructure (Center C))
    (hu : CenterTwistInducedBy r.toBraidingTwist.toPivotal u.toBraidingTwist)
    (sep : Function.Injective (hopfLinkCharacter r))
local notation "b" => braidedPairLabel r sep

include hu in
/-- The Hopf character of a braided pair evaluates on another pair by
`χ_(i,j)(x,y) = χᵢ(x) * χⱼ(yᘁ)`, with `χᵢ(x) = S i x / d i`. -/
theorem braidedPair_character (i j x y : L) :
    hopfLinkCharacter u (b (i,j)) (GrothendieckRing.of (b (x,y)).rep) =
      (S i x / d i) * (S j (fusionDualClass ℂ y) / d j) := by
  let f : (b (i,j)).rep.1 ≅ i.rep ⊗ j.rep :=
    (Center.forget C).mapIso (braidedPairLabelRepIso r sep i j)
  have dim : pivotalDimension ℂ P (b (i,j)).rep.1 = pivotalDimension ℂ P (i.rep ⊗ j.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso P f)
  rw [hopfLinkCharacter_simple, braidedPair_sMatrix P r (fun _ => rfl) u hu r.isSpherical sep,
    centerDimension_eq_pivotalDimension P u hu, dim, pivotalDimension_tensor, sMatrix_dual_right,
    div_mul_div_comm]

include hu in
/-- If `σ` moves the original Hopf characters by `π`, the paired central
characters move by `(i,j) ↦ (π i, π j)`. -/
theorem braidedPair_character_galois (σ : ℂ ≃+* ℂ) (π : Equiv.Perm L)
    (move : ∀ i x, σ (S i x / d i) = S (π i) x / d (π i)) (i j : L) :
    σ.toRingHom.comp (hopfLinkCharacter u (b (i,j))) = hopfLinkCharacter u (b (π i,π j)) := by
  let := FusionCategory.ofExisting ℂ (Center C)
  let B := simpleBasis (C := Center C) ℂ
  apply RingHom.ext
  intro X
  rw [← B.sum_repr X]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (_ • ·)
  obtain ⟨⟨x,y⟩,rfl⟩ := (braidedPairEquiv r P r.isSpherical sep u hu).surjective a
  simp only [B, simpleBasis_apply, braidedPairEquiv_apply, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, braidedPair_character r u hu sep,
    map_mul, move]

end Pairs

include hm in

/-- For every complex modular category, one permutation `π` acts on
the Hopf characters and satisfies `σ²(t i / t j) = t (π i) / t (π j)`. -/
theorem ribbon_galois_twist_ratios (σ : ℂ ≃+* ℂ) :
    ∃ π : Equiv.Perm L, (∀ i x, σ (S i x / d i) = S (π i) x / d (π i)) ∧
      ∀ i j, σ (σ (t i / t j)) = t (π i) / t (π j) := by
  obtain ⟨π,hπ⟩ := (modularDatumOfRibbon ℂ r hm).galois_columns σ
  have move (i x : L) : σ (S i x / d i) = S (π i) x / d (π i) := by
    have h := hπ i x
    change σ (S x i / S (fusionUnitClass ℂ) i) = S x (π i) / S (fusionUnitClass ℂ) (π i) at h
    rw [sMatrix_vacuum_over, sMatrix_vacuum_over, sMatrix_swap r x i, sMatrix_swap r x (π i)] at h
    exact h
  refine ⟨π, move, fun i j => ?_⟩
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let u := ribbonCenterOfSpherical ℂ P r.isSpherical
  have hu : CenterTwistInducedBy P u.toBraidingTwist := centerBraidingTwist_induced P
  let sep := hopfLinkCharacter_injective_of_isModular r hm
  have e := centerSquaredTwistSymmetry P r.isSpherical u hu σ _ _
    (braidedPair_character_galois r u hu sep σ π move i j)
  simp only [braidedPairLabel_twist r P (fun _ => rfl) sep u hu, ← div_eq_mul_inv] at e
  exact e

end CatLib.FusionCenter
