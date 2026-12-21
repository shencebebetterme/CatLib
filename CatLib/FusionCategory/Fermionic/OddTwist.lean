/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:33:05 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Difference
public import CatLib.FusionCategory.Witt.SpinCharge
public import CatLib.FusionCategory.Pointed.InvertibleSubcategory
public import CatLib.FusionCategory.NearIntegral.Twists
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # The common twist off the two fermionic lines -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 900000
variable {X : Witt.Model ℂ} [Fintype (SimpleClass X.C)] {r : RibbonStructure X.C}
local notation "L" => SimpleClass X.C
local notation "u" => fusionUnitClass (C := X.C) ℂ
local notation "t" => twistScalar ℂ r
local notation "weight" => (fun i : L => fusionFPDim ℂ (SimpleClass.rep i) ^ 2)

theorem off_lines_all (hr : PositiveRibbon r) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (f : L) (hf : IsFermion f.rep) :
    (∃ a : L, a ≠ u ∧ a ≠ f) ∧ ∀ a : L, a ≠ u → a ≠ f → t a = multiplicativeCentralCharge r := by
  let z := multiplicativeCentralCharge r
  have zn : ‖z‖ = 1 :=
    multiplicativeCentralCharge_norm r (r.isModular_iff_isMugerNondegenerate.mpr X.nd)
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (zn.trans_ne one_ne_zero)
  have fu : f ≠ u := fun e => hf.ne_unit ⟨eqToIso (congrArg SimpleClass.rep e) ≪≫
    fusionUnitClassRepIso ℂ⟩
  let s := (Finset.univ.erase u).erase f
  have hu : weight u = 1 := by
    change fusionFPDim ℂ (u).rep ^ 2 = 1
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit, one_pow]
  have hf' : weight f = 1 := by
    change fusionFPDim ℂ f.rep ^ 2 = 1
    rw [fusionFPDim_rep_of_invertible ℂ _ hf.invertible, one_pow]
  dsimp only at hu hf'
  have tf : t f = -1 := smul_left_injective ℂ (id_nonzero f.rep)
    ((twistScalar_smul_id ℂ r f).trans (ModularHeight.fermion_twist hr hf))
  have decomp {M : Type} [AddCommMonoid M] (g : L → M) :
      ∑ i, g i = ∑ i ∈ s, g i + g f + g u := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨fu, Finset.mem_univ f⟩)]
  have mass : ∑ i, weight i = 4 :=
    (fusionGlobalFPDim_numbering ℂ (Equiv.refl L)).symm.trans dim
  rw [decomp, hu, hf'] at mass
  have total : ∑ i ∈ s, weight i = 2 := by linarith
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ by
    intro e; simp [e] at total)
  have sum : ∑ i, t i * (weight i : ℂ) = 2 * z := gauss_four (X := X) hr rfl dim
  rw [decomp] at sum
  dsimp only at sum
  rw [hu, hf', tf, twistScalar_vacuum_over] at sum
  have phase : ∑ i ∈ s, t i * (weight i : ℂ) = 2 * z := by simpa using sum
  have h : ∑ i : s, (weight i.val : ℂ) * (t i.val / z) = ∑ i : s, (weight i.val : ℂ) := by
    simp_rw [← mul_div_assoc, mul_comm (↑(weight _) : ℂ)]
    rw [← Finset.sum_div, ← Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => t i * (weight i : ℂ)),
      ← Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => (weight i : ℂ)), phase,
      ← Complex.ofReal_sum, total]
    simp [nz]
  simp only [s, Finset.mem_erase] at ha
  refine ⟨⟨a,ha.2.1,ha.1⟩, fun b hb bf => ?_⟩
  have eq := phases_eq_one_of_sum_eq_mass (w := fun i : s => weight i.val)
    (z := fun i : s => t i.val / z) (fun i => pow_pos (fusionFPDim_rep_pos ℂ i.val) 2)
    (fun i => by rw [norm_div, ribbonTwist_norm_one, zn, div_one]) h ⟨b,by simp [s,hb,bf]⟩
  exact (div_eq_one_iff_eq nz).mp eq

theorem off_lines (hr : PositiveRibbon r) (dim : fusionGlobalFPDim (C := X.C) ℂ = 4)
    (f : L) (hf : IsFermion f.rep) :
    ∃ a : L, a ≠ u ∧ a ≠ f ∧ t a = multiplicativeCentralCharge r := by
  obtain ⟨⟨a,au,af⟩,H⟩ := off_lines_all (X := X) hr dim f hf
  exact ⟨a,au,af,H a au af⟩

end CatLib.Fermionic
