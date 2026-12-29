/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:49:04 +08:00
-/
module

public import CatLib.Models.Ising.BraidedClassification
public import CatLib.Models.Ising.SpinPairing
public import CatLib.FusionCategory.FSymbol.Dual
public import CatLib.FusionCategory.FSymbol.Multiplicity

/-! # Forgetting the braiding of an Ising category

The multiplicity-free model and the graded Tambara–Yamagami model use
different spaces of labels and different presentations of an associator.
The self-pairing trace on the spin line computes their common tensor
invariant and shows which of the two tensor categories underlies each
of the eight braided categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace TensorCategory.Sixteen
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {ι : SVec ℂ ⥤ C} {θ : ℂ}

/-- The spin line in any standard presentation is noninvertible and has
self-pairing trace `1/τ`. Both triangle identities use the actual basis
vectors and dual projections in the presentation. -/
theorem IsIsingType.spin_trace (h : IsIsingType θ ι) (root : θ ^ 8 = -1) :
    ∃ X : C, Simple X ∧ ¬ IsTensorInvertible X ∧
      ∃ p : ExactPairing X X, pairingTrace ℂ p p = (isingTau θ)⁻¹ := by
  obtain ⟨Q,ε,hu,hg,hF,_,_⟩ := h
  let e : IsingLabel := some 1
  have vac : _root_.TambaraYamagami.fusion none none e := by decide
  have left : _root_.TambaraYamagami.fusion e none none := rfl
  have right : _root_.TambaraYamagami.fusion none e none := rfl
  have s := Q.simple hg none
  refine ⟨Q.X none, s, ?_, ?_⟩
  · intro inv
    let := inv.isEquivalence_tensorLeft
    let : Simple (Q.X none ⊗ Q.X none) := simple_obj (tensorLeft (Q.X none)) _
    let := Q.simple hg e
    let := Q.simple hg isingFermion
    have fer : _root_.TambaraYamagami.fusion none none isingFermion := by decide
    let := isIso_of_hom_simple (Q.v_ne_zero vac)
    let := isIso_of_hom_simple (Q.v_ne_zero fer)
    let j := asIso (Q.v none none isingFermion) ≪≫ (asIso (Q.v none none e)).symm
    exact (isIso_iff_nonzero j.hom).mp inferInstance
      (Q.hom_eq_zero _ _ isingFermion_ne j.hom)
  · have nz : isingTau θ ≠ 0 := by
      intro zero
      have hτ := two_mul_isingTau_sq root
      norm_num [zero] at hτ
    have zig : (isingTau θ)⁻¹ * Q.fSymbol none none none none e e = 1 := by
      rw [hF]
      exact _root_.TambaraYamagami.zigzag_mul_fSymbol isingChar _ nz none
    have zag : (isingTau θ)⁻¹ * Q.fSymbolInv none none none none e e = 1 := by
      have inv := Q.fSymbol_isInverse
      rw [hF] at inv
      rw [inv.eq_of_isInverse (isingExtensionData root).coherent.2.2.1 vac left vac right]
      exact _root_.TambaraYamagami.zigzag_mul_fSymbolInv isingChar _ nz none
    let p := Q.exactPairing hu none none (isingTau θ)⁻¹ zig zag
    refine ⟨p, (pairingTrace_eq_iff _ _ _ _).mpr ?_⟩
    change ((isingTau θ)⁻¹ • (ε.hom ≫ Q.v none none e)) ≫ Q.w none none e ≫ ε.inv = _
    rw [Linear.smul_comp, Category.assoc, ← Category.assoc (Q.v none none e), Q.v_w _ _ _ vac,
      Category.id_comp, ε.hom_inv_id]

end TensorCategory.Sixteen

namespace Ising
open CatLib.TambaraYamagami

/-- The normalizing scalar obtained by forgetting the braiding is the
vacuum entry of the charged three-spin associator. -/
theorem Charge.tau (z : Charge) :
    cyclicTau 2 z.marking.sign = Sixteen.isingTau z := by
  obtain ⟨X,s,n,p,hp⟩ := Sixteen.IsIsingType.spin_trace z.standard z.property
  exact inv_injective ((z.marking.spin_trace n p).symm.trans hp)

/-- In the positive convention the tensor sign is `(θ² + θ⁻²)/√2`. -/
theorem Charge.sign (z : Charge) :
    ((z.marking.sign : ℤ) : ℂ) = MinimalExtension.isingSign z := by
  have h := z.tau
  rw [cyclicTau, Nat.cast_ofNat, div_eq_iff Sixteen.ofReal_sqrt_two_ne_zero] at h
  exact h.trans (mul_comm _ _)

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (Q : Marking C)

/-- The forgetful map from braided to tensor classes on arbitrary Ising
categorifications. -/
theorem Marking.sign_eq_charge_sign : Q.sign = Q.charge.marking.sign :=
  (Q.based_iff_sign Q.charge.marking).mp ((Q.based_iff Q.charge.marking).mpr
    (((isBraidedEquivalent_iff_nonempty _ _ _).mpr ⟨Q.equivalence⟩).isTensorEquivalent))

/-- The sign is the normalized sum of the spin twist squared and its inverse. -/
theorem Marking.sign_of_charge : ((Q.sign : ℤ) : ℂ) = MinimalExtension.isingSign Q.charge := by
  rw [Q.sign_eq_charge_sign, Charge.sign]

/-- A charge determines precisely which concrete Tambara–Yamagami model
can receive a linear monoidal equivalence from the category. -/
theorem Marking.tensor_iff_charge (ε : ℤˣ) :
    IsTensorEquivalent ℂ C (TensorModel ε) ↔
      (Q.charge : ℂ) ^ 2 + ((Q.charge : ℂ) ^ 2)⁻¹ = ((ε : ℤ) : ℂ) * (Real.sqrt 2 : ℂ) := by
  rw [Q.tensor_iff_sign, MinimalExtension.sq_add_inv_sq_eq, ← Q.sign_of_charge]
  constructor
  · intro e
    rw [e]
  · intro eq
    exact Units.ext (Int.cast_injective (α := ℂ)
      (mul_right_cancel₀ Sixteen.ofReal_sqrt_two_ne_zero eq))

end Ising
end CatLib
