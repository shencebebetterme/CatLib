/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:22:00 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryCharge
public import CatLib.FusionCategory.Fermionic.OddTwist
public import CatLib.Modular.SelfCrossing

/-!
# The positive twist and the braiding invariant in dimension four

On both kinds of minimal modular extension of `sVec`, the self-crossing trace on
an odd simple is the same positive normalization of the braiding invariant and
of the twist. This identifies the invariant with the multiplicative central charge.

The statement follows quantum-topology 4934c65, R0491, copyright 2026 Anthropic PBC,
Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}

namespace FusionCenter

/-- A diagonal endomorphism of a binary biproduct has trace equal to the sum
of the two eigenvalues weighted by the ribbon dimensions. -/
theorem ribbonTrace_diagonal_bicone (r : RibbonStructure C) {X Y W : C}
    (b : BinaryBicone X Y) (hb : b.IsBilimit) (t : W ≅ b.pt) (g : W ⟶ W)
    {x y : ℂ} (hx : (b.inl ≫ t.inv) ≫ g = x • (b.inl ≫ t.inv))
    (hy : (b.inr ≫ t.inv) ≫ g = y • (b.inr ≫ t.inv)) :
    ribbonTrace ℂ r W g =
      x * ribbonTrace ℂ r X (𝟙 _) + y * ribbonTrace ℂ r Y (𝟙 _) := by
  have e : g = (t.hom ≫ b.fst) ≫ ((b.inl ≫ t.inv) ≫ g) +
      (t.hom ≫ b.snd) ≫ ((b.inr ≫ t.inv) ≫ g) := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_add, ← Category.assoc b.fst, ← Category.assoc b.snd,
      ← Preadditive.add_comp, IsBilimit.binary_total hb, Category.id_comp, Iso.hom_inv_id_assoc]
  have cyc {V : C} (p : W ⟶ V) (i : V ⟶ W) :
      ribbonTrace ℂ r W (p ≫ i) = ribbonTrace ℂ r V (i ≫ p) :=
    congrArg (TensorCategory.unitEndEquiv C ℂ).symm (r.trace_cyclic p i)
  rw [e, map_add, cyc, cyc, hx, hy]
  simp only [Linear.smul_comp, Category.assoc, Iso.inv_hom_id_assoc, b.inl_fst, b.inr_snd,
    map_smul, smul_eq_mul]

/-- A positive twist scalar is the trace of a self-crossing divided by the
Frobenius–Perron dimension of the strand. -/
theorem PositiveRibbon.self_crossing {X : C} [Simple X] {z : ℂ} (hr : PositiveRibbon r)
    (h : r.θ.hom.app X = z • 𝟙 X) :
    ribbonTrace ℂ r (X ⊗ X) (β_ X X).hom = z * (fusionFPDim ℂ X : ℂ) := by
  let i := SimpleClass.of X
  let e : i.rep ≅ X := SimpleClass.repOfIso X
  have a := ribbonTrace_self_braiding ℂ r i
  have k : ribbonTrace ℂ r (X ⊗ X)
      ((e ⊗ᵢ e).inv ≫ (β_ i.rep i.rep).hom ≫ (e ⊗ᵢ e).hom) =
      ribbonTrace ℂ r (i.rep ⊗ i.rep) (β_ i.rep i.rep).hom :=
    congrArg (TensorCategory.unitEndEquiv C ℂ).symm
      (r.trace_conjugate (e ⊗ᵢ e) (β_ i.rep i.rep).hom)
  erw [← braiding_naturality e.hom e.hom] at k
  erw [Iso.inv_hom_id_assoc (e ⊗ᵢ e)] at k
  exact k.trans (a.trans (by
    rw [twistScalar_of_iso r i e h, ← ribbonTrace_id_eq_ribbonSimpleDimensionOver,
      hr.dimension, fusionFPDim_iso ℂ e]))

/-- An invertible object always has positive ribbon dimension one. -/
theorem PositiveRibbon.invertible_dim (hr : PositiveRibbon r) {X : C}
    (hx : IsTensorInvertible X) : ribbonTrace ℂ r X (𝟙 _) = 1 := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  have := hx.simple
  rw [hr.dimension, ← fusionFPDim_iso ℂ (SimpleClass.repOfIso X),
    fusionFPDim_rep_of_invertible ℂ (.of X) (hx.of_iso (SimpleClass.repOfIso X).symm),
    Complex.ofReal_one]

end FusionCenter

namespace TensorCategory.IsMinimalExtension
open Sixteen
variable {ι : SVec ℂ ⥤ C} [ι.Braided] (h : IsMinimalExtension ι)
local notation "ψ" => ι.obj (SVec.oddLine ℂ)

include h

theorem fermion : IsFermion ψ := by
  have := h.additive
  exact Fermionic.oddLine.map ι

/-- The spin simple has dimension `√2`, by the two summands of its tensor square. -/
theorem spin_dim (hr : PositiveRibbon r) {X : C} [Simple X] (b : BinaryBicone (𝟙_ C) ψ)
    (hb : b.IsBilimit) (t : X ⊗ X ≅ b.pt) :
    FusionCenter.ribbonTrace ℂ r X (𝟙 _) = (Real.sqrt 2 : ℂ) := by
  have e := ribbonTrace_diagonal_bicone r b hb t (𝟙 _) (x := 1) (y := 1)
    (by simp) (by simp)
  rw [ribbonTrace_tensorUnit, hr.invertible_dim h.fermion.invertible,
    hr.dimension_eq_fpDim, fusionFPDim_tensor] at e
  rw [hr.dimension]
  have sq : fusionFPDim ℂ X ^ 2 = 2 := by
    rw [pow_two]
    exact_mod_cast (show ((fusionFPDim ℂ X * fusionFPDim ℂ X : ℝ) : ℂ) = 2 by rw [e]; norm_num)
  rw [← sq, Real.sqrt_sq]
  rw [← fusionFPDim_iso ℂ (SimpleClass.repOfIso X)]
  exact (fusionFPDim_rep_pos ℂ (.of X)).le

variable [Fintype (SimpleClass C)]

/-- Away from the unit and the fermion the common twist is the central charge.
The comparison with a standard unitary model preserves the two marked lines. -/
theorem twist_off_lines (hr : PositiveRibbon r) {X : C} [Simple X]
    (hu : IsEmpty (X ≅ 𝟙_ C)) (hf : IsEmpty (X ≅ ψ)) :
    r.θ.hom.app X = multiplicativeCentralCharge r • 𝟙 X := by
  obtain ⟨A, e⟩ := h.exists_modularExtension_sVec
  obtain ⟨E, α, _⟩ := e.symm
  let F : C ⥤ A.toMinimal.X.C := E.equiv.functor
  let := SimpleClass.fintype ℂ A.toMinimal.X.C
  obtain ⟨s,hs⟩ := pseudoUnitary_iff_positiveRibbon.mp (Mext.pseudoUnitary A)
  have dim := (SuperWitt.isMinimalExtension_iff (B := SuperWitt.sVec ℂ)
    (U := A.toMinimal.X) A.toMinimal.i).mp A.toMinimal.minimal
  have d : fusionGlobalFPDim (C := A.toMinimal.X.C) ℂ = 4 := by
    rw [← dim]
    change 2 * fusionGlobalFPDim (C := SVec ℂ) ℂ = 4
    rw [SVec.globalFPDim]
    norm_num
  let f := A.toMinimal.ι.obj (SVec.oddLine ℂ)
  have fF : IsFermion f := Fermionic.oddLine.map A.toMinimal.ι
  have := fF.simple
  let := simple_obj F X
  let i := SimpleClass.of (F.obj X)
  let j := SimpleClass.of f
  let u := fusionUnitClass (C := A.toMinimal.X.C) ℂ
  let a : i.rep ≅ F.obj X := SimpleClass.repOfIso _
  let b : j.rep ≅ f := SimpleClass.repOfIso _
  have ne : i ≠ u := fun e => hu.false (F.preimageIso
    (a.symm ≪≫ eqToIso (congrArg SimpleClass.rep e) ≪≫ fusionUnitClassRepIso ℂ ≪≫
      Functor.Monoidal.εIso F))
  have nf : i ≠ j := fun e => hf.false (F.preimageIso
    (a.symm ≪≫ eqToIso (congrArg SimpleClass.rep e) ≪≫ b ≪≫ (α.app (SVec.oddLine ℂ)).symm))
  have eq := (Fermionic.off_lines_all (X := A.toMinimal.X) hs d j
    (Fermionic.transport fF b)).2 i ne nf
  apply F.map_injective
  erw [hr.map_app hs F E.equiv.fullyFaithfulFunctor, F.map_smul, F.map_id,
    hr.charge_equiv hs (show LinearBraidedEquivalence ℂ C A.toMinimal.X.C from E), ← eq]
  exact scalarTwist_iso s a.symm (FusionCenter.twistScalar_smul_id ℂ s i).symm

/-- On the Ising and pointed branches alike, the root defined by braiding
is precisely the normalized Gauss sum of a positive ribbon. -/
theorem isInvariant_charge (hr : PositiveRibbon r) :
    IsInvariant ι (multiplicativeCentralCharge r) := by
  have := h.isFusion
  have := h.simple_fermion
  have := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨ξ, inv⟩ := h.exists_isInvariant
  suffices ξ = multiplicativeCentralCharge r by rwa [← this]
  rcases h.exists_ising_or_pointed with
    ⟨σ, hσ, ho, hu, hf, hall, _, b, ⟨hb⟩, ⟨t⟩⟩ | ⟨a, ha, ho, hu, hf, _, _, hinv⟩
  · obtain ⟨x,hx⟩ := exists_eq_smul_inl_comp b hb t
      (AdmitsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C)) h.hom_unit_fermion_eq_zero
      ((b.inl ≫ t.inv) ≫ (β_ σ σ).hom)
    obtain ⟨y,hy⟩ := exists_eq_smul_inr_comp b hb t
      (AdmitsLocallyFinite.bijective_algebraMap_end ℂ ψ) h.hom_fermion_unit_eq_zero
      ((b.inr ≫ t.inv) ≫ (β_ σ σ).hom)
    have e := ribbonTrace_diagonal_bicone r b hb t (β_ σ σ).hom hx hy
    rw [ribbonTrace_tensorUnit, hr.invertible_dim h.fermion.invertible,
      mul_one, mul_one, hr.self_crossing (h.twist_off_lines hr hu hf),
      ← hr.dimension σ, h.spin_dim hr b hb t] at e
    exact mul_right_cancel₀ ofReal_sqrt_two_ne_zero
      ((h.mul_sqrt_two_eq_of_bicone ho hall b hb t hx hy inv).trans e.symm)
  · have e := hr.self_crossing (h.twist_off_lines hr hu hf)
    rw [h.braiding_self_eq_smul_of_isInvariant inv ho hinv, map_smul, smul_eq_mul,
      hr.invertible_dim (hinv.tensor hinv), ← hr.dimension a, hr.invertible_dim hinv,
      mul_one, mul_one] at e
    exact e

/-- The marked F- and R-symbol normal form is indexed by the positive central charge. -/
theorem hasType_charge (hr : PositiveRibbon r) : HasType (multiplicativeCentralCharge r) ι :=
  h.hasType (h.isInvariant_charge hr)

end TensorCategory.IsMinimalExtension
end CatLib
