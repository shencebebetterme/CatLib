/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:19:30 +08:00
-/
module

public import CatLib.Models.Ising.Braidings
public import CatLib.Models.Ising.BasedData
public import CatLib.Models.TambaraYamagami.RibbonEquivalence

/-! # Identifying Siehler's exchange parameters with the Ising charge

Compare the two eigenvalues on the spin square. They are unchanged
by rescaling the two trivalent vertices, so an arbitrary normalized
Tambara–Yamagami trivalent basis can be used. If ξ is the positive
spin twist and ε the tensor sign, the exchange root is ε / ξ and
the nontrivial refinement value is −ξ⁴. -/

@[expose] public section
noncomputable section
namespace CatLib.Ising
open CategoryTheory MonoidalCategory TensorCategory CatLib.TambaraYamagami
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C)

/-- Normalize an Ising category with its existing identification of
the Grothendieck ring. -/
def Marking.exchangeBasis : NormalBasis (ZMod 2) C :=
  (NormalBasis.of_labels (isingLabels.symm.trans Q.indices) Q.tambaraYamagami).choose

theorem Marking.normalization (P : NormalBasis (ZMod 2) C) :
    P.τ = cyclicTau 2 Q.sign := by
  obtain ⟨i⟩ := (P.tensor_iff (NormalBasis.standard
    (cyclicBicharacter 2) (cyclicTau 2 Q.sign))).mp Q.tensor
  exact i.map_scalar.symm

/-- The charge parametrization and the signed refinement parametrization
describe the very same choices of braiding on the given category. -/
def Marking.exchangeCharges (P : NormalBasis (ZMod 2) C) :
    BraidingParameter P.χ P.τ ≃ {z : Charge // z.marking.sign = Q.sign} :=
  P.braidingEquiv.symm.trans Q.braidings

end

private def chargeLabels : TambaraYamagami.Label (ZMod 2) ≃ Sixteen.IsingLabel :=
  (labelEquivOption _).trans (Equiv.optionCongr Multiplicative.ofAdd)

private theorem charge_fusion : ∀ a b c, allowed a b c ↔
    _root_.TambaraYamagami.fusion (chargeLabels a) (chargeLabels b) (chargeLabels c) := by
  decide +kernel

private theorem fixed (f : ZMod 2 ≃+ ZMod 2) (s : TambaraYamagami.Label (ZMod 2)) :
    labelEquiv f s = s := by
  cases s with
  | duality => rfl
  | grp a =>
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h a with rfl|rfl
    · simp
    · have p : f 1 ≠ 0 := fun e => one_ne_zero (f.injective (e.trans (map_zero f).symm))
      rw [labelEquiv_grp,(h (f 1)).resolve_left p]

namespace Marking
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (Q : Marking C) (P : NormalBasis (ZMod 2) C)

/-- Both spin-square channels, with the original charge convention. -/
theorem spin_exchange (a : ZMod 2) :
    P.parameter.α / (P.parameter.q.val a : ℂ) =
      Sixteen.isingR Q.charge none none (some (Multiplicative.ofAdd a)) := by
  obtain ⟨S,ε,u,g,_,hr,_⟩ := Q.charge.standard
  let R := S.reindex chargeLabels charge_fusion
  obtain ⟨δ,v⟩ := S.reindex_unital chargeLabels charge_fusion u
    (show chargeLabels (.grp 0) = some 1 from rfl)
  obtain ⟨W,w⟩ := NormalBasis.of_basis R δ v (S.reindex_generates chargeLabels charge_fusion g)
  obtain ⟨i,obj⟩ := P.map_labels W Q.equivalence.equiv
  have j (b) : Q.equivalence.equiv.functor.obj (P.basis.X b) ≅ R.X b :=
    (obj b).some ≪≫ eqToIso (by rw [w,fixed])
  have t := P.basis.rSymbol_square R Q.equivalence.equiv.functor j .duality (.grp a)
  rw [P.rSymbol] at t
  rw [← hr]
  exact t

theorem exchangeRoot :
    P.parameter.α = ((Q.sign : ℤ) : ℂ) / (Q.charge : ℂ) := by
  have e := Q.spin_exchange P 0
  simp [P.parameter.q.property.zero,Sixteen.isingR] at e
  have nz := Q.charge.primitive.ne_zero (by decide)
  have sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [e,Q.sign_of_charge,MinimalExtension.isingSign,Sixteen.isingTau,eq_div_iff nz,
    div_mul_eq_mul_div,div_eq_iff Sixteen.ofReal_sqrt_two_ne_zero]
  linear_combination (((Q.charge : ℂ) ^ 6 - (Q.charge : ℂ) ^ 2) / 2) * sq

theorem refinementValue :
    (P.parameter.q.val 1 : ℂ) = -(Q.charge : ℂ) ^ 4 := by
  have e := Q.spin_exchange P 0
  have d := Q.spin_exchange P 1
  simp [P.parameter.q.property.zero,Sixteen.isingR] at e d
  have m := div_ne_zero P.parameter.α_ne_zero (Units.ne_zero (P.parameter.q.val 1))
  apply mul_left_cancel₀ m
  rw [div_mul_cancel₀ _ (Units.ne_zero _),d,e]
  field_simp [Sixteen.ofReal_sqrt_two_ne_zero]
  linear_combination (Q.charge : ℂ) * Q.charge.property

/-- The two ribbon signs in the charge convention and the normalized
exchange convention differ by the tensor sign. -/
theorem ribbonSign (b : Bool) :
    (P.ribbonEquiv (Q.ribbons b)).val = (spinSign b 2 : ℂ) * ((Q.sign : ℤ) : ℂ) := by
  have obj : Q.exchangeBasis.basis.X .duality = (Q.labels 2).rep :=
    congrFun (NormalBasis.of_labels (isingLabels.symm.trans Q.indices)
      Q.tambaraYamagami).choose_spec .duality
  rw [(P.map_ribbon_iff Q.exchangeBasis (Q.ribbons b) (Q.ribbons b)
    LinearBraidedEquivalence.refl).mp (fun _ => rfl)]
  change TensorCategory.twistScalar ℂ (Q.ribbons b).θ (Q.exchangeBasis.basis.X .duality) *
    Q.exchangeBasis.parameter.α = _
  rw [obj,Q.exchangeRoot]
  change FusionCenter.twistScalar ℂ (Q.ribbons b) (Q.labels 2) * _ = _
  rw [Q.ribbons_twist]
  change (spinSign b 2 : ℂ) * (Q.charge : ℂ) * _ = _
  rw [mul_assoc,mul_div_cancel₀ _ (Q.charge.primitive.ne_zero (by decide))]

theorem positive_iff_sign (r : RibbonStructure C) :
    FusionCenter.PositiveRibbon r ↔ (P.ribbonEquiv r).val = ((Q.sign : ℤ) : ℂ) := by
  have e : (P.ribbonEquiv (Q.ribbons false)).val = ((Q.sign : ℤ) : ℂ) := by
    simp [Q.ribbonSign P,spinSign]
  rw [Q.positive_iff,Q.ribbons.symm_apply_eq,← e]
  exact ⟨fun h => congrArg _ (congrArg P.ribbonEquiv h),
    fun h => P.ribbonEquiv.injective (Subtype.ext h)⟩

end Marking

/-- Reading the charge directly from the exchange root fixes the sign
that would remain ambiguous if only the two monodromies were known. -/
theorem Marking.exchangeCharges_val {C : Type*} [Category* C] [FusionCategory ℂ C]
    (Q : Marking C) (P : NormalBasis (ZMod 2) C) (p : BraidingParameter P.χ P.τ) :
    ((Q.exchangeCharges P p).val : ℂ) = ((Q.sign : ℤ) : ℂ) / p.α := by
  let := P.braidingEquiv.symm p
  let := BraidedFusionCategory.ofExisting ℂ C
  have e : P.parameter = p := P.braidingEquiv.apply_symm_apply p
  change (Q.charge : ℂ) = _
  rw [← e,eq_div_iff P.parameter.α_ne_zero,Q.exchangeRoot,
    mul_div_cancel₀ _ (Q.charge.primitive.ne_zero (by decide))]

end CatLib.Ising
