/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, FrobeniusSchur/Generalized.lean.
-/
module
public import CatLib.TensorCategory.TensorPower.Grothendieck
public import CatLib.TensorCategory.TensorPower.Dual

public import CatLib.FusionCategory.Indicators.CentralRotationTrace

/-! # Generalized Frobenius–Schur indicators for signed indices

A negative degree reverses the winding and replaces the ordinary object
by its dual. At zero degree the two orientations give powers of dual
loops on the space of morphisms to the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter GrothendieckRing
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The label of the strand closed around the central source in degree zero. -/
def windingLabel {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (V : C) : ℤ → C
  | .ofNat 0 => 𝟙_ C
  | .ofNat (n+1) => (tensorPowerObject V (n+1))ᘁ
  | .negSucc n => tensorPowerObject V (n+1)

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)

/-- The generalized indicator of an arbitrary central object and an ordinary
object in all integer degrees and windings. -/
def signedIndicator (Z : Center C) (V : C) : ℤ → ℤ → ℂ
  | .ofNat 0, l => loopTrace p Z (windingLabel V l)
  | .ofNat (m+1), l => centralWindingTrace p r ht Z V m l
  | .negSucc m, l => centralWindingTrace p r ht Z (Vᘁ : C) m (-l)

local notation "ν" => signedIndicator p r ht
local notation "L" => SimpleClass (Center C)

@[simp] theorem signedIndicator_zero (Z : Center C) (V : C) (l : ℤ) :
    ν Z V 0 l = loopTrace p Z (windingLabel V l) := rfl

theorem signedIndicator_zero_zero (Z : Center C) (V : C) :
    ν Z V 0 0 = (Module.finrank ℂ (Z.1 ⟶ 𝟙_ C) : ℂ) := by
  change LinearMap.trace ℂ _ (functionalAction p Z (of (𝟙_ C))) = _
  rw [of_unit, map_one, LinearMap.trace_one]

/-- Nonnegative zero-degree windings are repeated loops of the dual. -/
theorem signedIndicator_zero_natCast (Z : Center C) (V : C) (n : ℕ) :
    ν Z V 0 (n : ℤ) =
      LinearMap.trace ℂ _ (functionalAction p Z (of (Vᘁ : C)) ^ n) := by
  cases n with
  | zero => rw [Nat.cast_zero, signedIndicator_zero_zero, pow_zero, LinearMap.trace_one]
  | succ n =>
    change loopTrace p Z (tensorPowerObject V (n+1))ᘁ = _
    rw [loopTrace_congr p Z (tensorPowerDualIso V (n+1)), loopTrace, of_tensorPowerObject, map_pow]

/-- Nonpositive zero-degree windings are repeated loops of the original object. -/
theorem signedIndicator_zero_neg_natCast (Z : Center C) (V : C) (n : ℕ) :
    ν Z V 0 (-(n : ℤ)) = LinearMap.trace ℂ _ (functionalAction p Z (of V) ^ n) := by
  cases n with
  | zero => rw [Nat.cast_zero, neg_zero, signedIndicator_zero_zero, pow_zero, LinearMap.trace_one]
  | succ n =>
    change loopTrace p Z (tensorPowerObject V (n+1)) = _
    rw [loopTrace, of_tensorPowerObject, map_pow]

/-- The trace does not depend on the choice of a central representative. -/
theorem signedIndicator_iso {Z W : Center C} (e : Z ≅ W) (V : C) (m l : ℤ) :
    ν Z V m l = ν W V m l := by
  match m with
  | .ofNat 0 => exact loopTrace_iso p e (windingLabel V l)
  | .ofNat (n+1) => exact trace_centralRotation_zpow_iso p r ht e V n l
  | .negSucc n => exact trace_centralRotation_zpow_iso p r ht e (Vᘁ : C) n (-l)

theorem signedIndicator_pos (Z : Center C) (V : C) (m : ℕ) (l : ℤ) :
    ν Z V ((m+1:ℕ):ℤ) l = centralWindingTrace p r ht Z V m l := rfl

/-- Positive degrees specialize definitionally to the rotation trace
already used for the modular action of the center. -/
theorem signedIndicator_rep (i : L) (V : C) (m : ℕ) (l : ℤ) :
    ν i.rep V ((m+1:ℕ):ℤ) l = generalizedIndicator p r ht i V m l := rfl

theorem signedIndicator_neg (Z : Center C) (V : C) (m : ℕ) (l : ℤ) :
    ν Z V (-((m+1:ℕ):ℤ)) l = ν Z (Vᘁ : C) ((m+1:ℕ):ℤ) (-l) := rfl

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Decomposition at arbitrary central inputs and signed indices. -/
theorem signedIndicator_eq_sum (Z : Center C) (V : C) (m l : ℤ) :
    ν Z V m l = ∑ i : L, (Module.finrank ℂ (i.rep ⟶ Z) : ℂ) * ν i.rep V m l := by
  match m with
  | .ofNat 0 => exact loopTrace_eq_sum p Z (windingLabel V l)
  | .ofNat (m+1) => exact centralWindingTrace_eq_sum p r ht Z V m l
  | .negSucc m => exact centralWindingTrace_eq_sum p r ht Z (Vᘁ : C) m (-l)

/-- Every signed indicator is integral, including zero degree, where
the operator need not have finite order. -/
theorem signedIndicator_isIntegral (Z : Center C) (V : C) (m l : ℤ) :
    IsIntegral ℤ (ν Z V m l) := by
  rw [signedIndicator_eq_sum p r ht Z]
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul (isIntegral_natCast _) ?_
  let N := orderOf (twistScalar ℂ r i)
  have : NeZero N := ⟨(twistScalar_isOfFinOrder ℂ r i
    (Vafa.simpleTwist_isOfFinOrder ℂ r i)).orderOf_pos.ne'⟩
  match m with
  | .ofNat 0 => exact loopTrace_isIntegral p i.rep (windingLabel V l)
  | .ofNat (m+1) => exact generalizedIndicator_isIntegral p r ht i V m l (N := N) (pow_orderOf_eq_one _)
  | .negSucc m =>
    exact generalizedIndicator_isIntegral p r ht i (Vᘁ : C) m (-l)
      (N := N) (pow_orderOf_eq_one _)

variable (hs : p.IsSpherical)
include hs

/-- Reversing any winding conjugates the indicator. -/
theorem signedIndicator_conj (Z : Center C) (V : C) (m l : ℤ) :
    conj (ν Z V m l) = ν Z V m (-l) := by
  rw [signedIndicator_eq_sum p r ht Z, signedIndicator_eq_sum p r ht Z V m (-l), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_natCast]
  congr 1
  match m with
  | .ofNat 0 =>
    match l with
    | .ofNat 0 => simp only [show (Int.ofNat 0) = 0 by rfl, neg_zero, signedIndicator_zero_zero, map_natCast]
    | .ofNat (n+1) =>
      apply (starRingEnd ℂ).injective
      rw [Complex.conj_conj]
      exact (loopTrace_conj p hs r ht i (tensorPowerObject V (n+1))).symm
    | .negSucc n => exact loopTrace_conj p hs r ht i (tensorPowerObject V (n+1))
  | .ofNat (m+1) => exact indicator_conj_winding p r ht i V m l
  | .negSucc m => exact indicator_conj_winding p r ht i (Vᘁ : C) m (-l)

variable {N : ℕ} [NeZero N] (period : ∀ i, twistScalar ℂ r i ^ N = 1)
include period

/-- The period of the twists, independent of both indices, defines the field
of the traces of all signed rotations and of the degree-zero loops. -/
theorem signedIndicator_mem_twistField (Z : Center C) (V : C) (m l : ℤ) :
    ν Z V m l ∈ indicatorValueField ℂ N := by
  rw [signedIndicator_eq_sum p r ht Z]
  let F := indicatorValueField ℂ N
  refine F.sum_mem fun i _ => F.mul_mem (F.natCast_mem _) ?_
  match m with
  | .ofNat 0 => exact loopTrace_mem_twistField p hs r ht period i (windingLabel V l)
  | .ofNat (m+1) => exact generalizedIndicator_mem_twistField p hs r ht period i V m l
  | .negSucc m => exact generalizedIndicator_mem_twistField p hs r ht period i (Vᘁ : C) m (-l)

end CatLib
