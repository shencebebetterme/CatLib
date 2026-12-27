/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:53:32 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.ByCharge

/-!
# The additive invariant of minimal extensions of super vector spaces

We use the exponential normalization for the classifying invariant.
This fixes the labels in `(1/2)ℤ/8ℤ`, including which pointed classes
have cyclic fusion and which have Klein fusion. The product is the
relative product over the marked copy of super vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.MinimalExtension
open CategoryTheory Sixteen FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical

/-- The relative product adds half-integer labels modulo eight. -/
def additiveInvariantEquiv : Additive (MinimalMext (SVec ℂ)) ≃+ HalfCharges :=
  invariantRootEquiv.toAdditive.trans HalfCharges.rootEquiv.symm

/-- The additive invariant before exponentiating. -/
def additiveInvariant (E : MinimalExtension (SVec ℂ)) : AddCircle (8 : ℚ) :=
  additiveInvariantEquiv (Additive.ofMul E.cls)

@[simp] theorem chargePhase_additiveInvariant (E : MinimalExtension (SVec ℂ)) :
    chargePhase E.additiveInvariant = (E.invariantRoot.val : ℂ) :=
  HalfCharges.phase_rootEquiv_symm E.invariantRoot

theorem additiveInvariant_eq_iff (E : MinimalExtension (SVec ℂ)) (c : AddCircle (8 : ℚ)) :
    E.additiveInvariant = c ↔ IsInvariant E.ι (chargePhase c) := by
  refine ⟨fun h => ?_, fun h => chargePhase_injective ?_⟩
  · rw [← h, chargePhase_additiveInvariant]
    exact E.isInvariant_invariantRoot
  · rw [chargePhase_additiveInvariant]
    exact E.isMinimalExtension.isInvariant_unique E.isInvariant_invariantRoot h

/-- The additive invariant computed from the braiding is the central charge
of every positive ribbon realization. -/
theorem additiveInvariant_eq (E : MinimalExtension (SVec ℂ))
    [Fintype (SimpleClass E.X.C)] {r : RibbonStructure E.X.C} (hr : PositiveRibbon r) :
    E.additiveInvariant = additiveCentralCharge r := by
  have eq := E.isMinimalExtension.isInvariant_unique E.isInvariant_invariantRoot
    (E.isMinimalExtension.isInvariant_charge hr)
  rw [additiveCentralCharge, ← eq, ← chargePhase_additiveInvariant, chargeOfPhase_chargePhase]

/-- Forgetting the dagger identifies the additive classification from
the braiding invariant with the Witt classification of unitary extensions. -/
theorem additiveInvariantEquiv_forget (x : Mext (SVec ℂ)) :
    additiveInvariantEquiv (Additive.ofMul (Mext.forgetEquiv x)) =
      Mext.charge (Additive.ofMul x) := by
  induction x using Quotient.ind with
  | _ A =>
    apply Subtype.ext
    change A.toMinimal.additiveInvariant = (Mext.charge (Additive.ofMul A.cls)).val
    obtain ⟨r, hr⟩ := pseudoUnitary_iff_positiveRibbon.mp (Mext.pseudoUnitary A)
    let := SimpleClass.fintype ℂ A.toMinimal.X.C
    rw [additiveInvariant_eq_iff, Mext.chargePhase_cls A hr]
    exact A.toMinimal.isMinimalExtension.isInvariant_charge hr

theorem additiveInvariant_of_product {A B R : MinimalExtension (SVec ℂ)}
    (h : IsRelativeProductOverSVec A.ι B.ι R.ι) :
    R.additiveInvariant = A.additiveInvariant + B.additiveInvariant := by
  unfold additiveInvariant
  rw [← mul_eq_of_product_overSVec h, ← AddSubgroup.coe_add, ← map_add]
  rfl

/-- Every extension admits an integral index, well defined modulo sixteen. -/
theorem exists_half_index (E : MinimalExtension (SVec ℂ)) :
    ∃ n : ℤ, E.additiveInvariant = ((n / 2 : ℚ) : AddCircle (8 : ℚ)) := by
  obtain ⟨n, hn⟩ := (additiveInvariantEquiv (Additive.ofMul E.cls)).property
  change n • ((1 / 2 : ℚ) : AddCircle (8 : ℚ)) = E.additiveInvariant at hn
  refine ⟨n, ?_⟩
  rw [← hn, ← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]

theorem half_index_eq_iff (m n : ℤ) :
    ((m / 2 : ℚ) : AddCircle (8 : ℚ)) = ((n / 2 : ℚ) : AddCircle (8 : ℚ)) ↔
      (16 : ℤ) ∣ m - n := by
  rw [coe_charge_eq_iff]
  push_cast
  rw [HalfCharges.phase_int, HalfCharges.phase_int, HalfCharges.phase_eq_iff]

theorem pow_half_index_iff (m : ℕ) (n : ℤ) :
    chargePhase ((n / 2 : ℚ) : AddCircle (8 : ℚ)) ^ m = 1 ↔
      (16 : ℤ) ∣ m * n := by
  rw [← chargePhase_nsmul, ← chargePhase_zero, chargePhase_injective.eq_iff,
    ← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc]
  simpa using half_index_eq_iff (m * n) 0

/-- An odd index gives the Ising family. The two even cases give the
fusion rules of the Klein four-group and of the cyclic group of order four. -/
theorem type_of_half_index (E : MinimalExtension (SVec ℂ)) (n : ℤ)
    (h : E.additiveInvariant = ((n / 2 : ℚ) : AddCircle (8 : ℚ))) :
    let z := chargePhase ((n / 2 : ℚ) : AddCircle (8 : ℚ))
    (Odd n → IsIsingType z E.ι) ∧
    ((4 : ℤ) ∣ n → IsKleinType z E.ι) ∧
    (Even n → ¬ (4 : ℤ) ∣ n → IsCyclicType z E.ι) := by
  obtain ⟨r, hr, hm⟩ := Mext.exists_positiveRibbon E.isMinimalExtension
  let := SimpleClass.fintype ℂ E.X.C
  have e := (E.additiveInvariant_eq hr).symm.trans h
  have ee : multiplicativeCentralCharge r =
      Complex.exp (2 * Real.pi * Complex.I * (n / 2) / 8) := by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using
      (additiveCentralCharge_eq_iff r hm _).mp e
  dsimp only
  rw [← e, chargePhase_additiveCentralCharge r hm]
  refine ⟨fun o => (E.isMinimalExtension.ising_of_odd hr ee o).1, fun k => ?_, fun even c => ?_⟩
  · have even := even_iff_two_dvd.mpr (dvd_trans (by decide : (2 : ℤ) ∣ 4) k)
    exact ((E.isMinimalExtension.pointed_of_even hr ee even).2.2.1 k).1
  · exact ((E.isMinimalExtension.pointed_of_even hr ee even).2.2.2.1 c).1

end CatLib.TensorCategory.MinimalExtension
