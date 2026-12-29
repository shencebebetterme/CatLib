/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:43:57 +08:00
-/
module

public import CatLib.Models.SlTwo.PhaseOrder
public import CatLib.Models.SlTwo.QuantumComparison
public import CatLib.Models.SlTwo.QuantumAdjunction
public import CatLib.TensorCategory.Functor.Equivalence

/-! # A tensor equivalence between the tilting quotient and SU(2)

The two generating self-adjunctions have the same loop precisely at
the standard root and its inverse. The intertwining equivalence extends
coherently to tensor powers of both parities. Agreement on the Weyl objects transfers the
monoidal structure to the original multiplicity-space comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Weyl
open CategoryTheory MonoidalCategory SlTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- Inversion preserves the order of the squared parameter. -/
theorem inv_primitive {k : Type} [Field k] {q : kˣ} {ℓ : ℕ}
    (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2)) :
    IsPrimitiveRoot (((q⁻¹ : kˣ) : k)^2) (ℓ+2) := by
  rw [Units.val_inv_eq_inv_val,inv_pow]
  exact h.inv

/-- The fundamental quantum integer determines an admissible parameter
up to inversion. The two parameters need not have the same order. -/
theorem quantumInteger_two_eq_iff_of_ne_inv {k : Type*} [Field k] {q r : kˣ}
    (h : (q : k) ≠ (q : k)⁻¹) (g : (r : k) ≠ (r : k)⁻¹) :
    quantumInteger k q 2 = quantumInteger k r 2 ↔ q = r ∨ q = r⁻¹ := by
  have two (x : kˣ) (hx : (x : k) ≠ (x : k)⁻¹) :
      quantumInteger k x 2 = (x : k) + (x : k)⁻¹ := by
    rw [quantumInteger, div_eq_iff (sub_ne_zero.mpr hx), zpow_neg, zpow_ofNat, ← inv_pow]
    ring
  rw [two q h, two r g]
  constructor
  · intro he
    have z : ((q : k) - r) * ((q : k) - (r : k)⁻¹) = 0 := by
      calc
        _ = (q : k) * ((q : k) - ((r : k) + (r : k)⁻¹)) + (r : k) * (r : k)⁻¹ := by ring
        _ = 0 := by rw [← he]; simp [mul_neg]
    rw [← Units.val_inv_eq_inv_val] at z
    exact (mul_eq_zero.mp z).imp (fun h => Units.ext (sub_eq_zero.mp h))
      (fun h => Units.ext (sub_eq_zero.mp h))
  · rintro (rfl | rfl)
    · rfl
    · simp [add_comm]

/-- Specialization to the parameters of two arbitrary levels. -/
theorem quantumInteger_two_eq_iff {k : Type} [Field k] {ℓ m : ℕ} {q r : kˣ}
    (h : IsPrimitiveRoot ((q : k)^2) (ℓ+2)) (g : IsPrimitiveRoot ((r : k)^2) (m+2)) :
    quantumInteger k q 2 = quantumInteger k r 2 ↔ q = r ∨ q = r⁻¹ :=
  quantumInteger_two_eq_iff_of_ne_inv (not_self_inverse h) (not_self_inverse g)

variable {ℓ : ℕ} {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
    [TensorStable (Tilting.qtrace q).relation] (pos : 0 < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2)))

local notation "M" => SU2 ℓ
local notation "N" => Tilting.Quotient q
local notation "D" => SU2.data ℓ

include pos in
/-- The multiplicity-space comparison admits a coherent tensorator exactly
when the fundamental quantum integer is the positive path eigenvalue. -/
theorem su2_monoidal_iff :
    Nonempty (su2 h).functor.Monoidal ↔
      quantumInteger ℂ q 2 = ((2 * Real.cos (Real.pi / ((ℓ+2 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  let := fusionCategory h pos
  let := (D).spinHalfPairing pos
  let := fundamentalPairing h pos
  let F := (su2 h).functor
  let : F.Additive := inferInstanceAs (generators h).comparison.functor.Additive
  let : F.Linear ℂ := inferInstanceAs ((generators h).comparison.functor.Linear ℂ)
  have w := (pieri h pos).monoidal_iff_loop ((D).pieri pos)
    (fundamentalPairing_loop h pos) ((D).spinHalf_loop pos) F (fun i => ⟨lineIso h i⟩)
  rw [neg_inj, (D).spinHalf_dim pos] at w
  exact w

include pos hq in
/-- The multiplicity-space equivalence admits a coherent tensorator for
the principal parameter at every positive level. -/
theorem su2_monoidal : Nonempty (su2 h).functor.Monoidal :=
  (su2_monoidal_iff h pos).mpr (quantumInteger_two h hq)

/-- The image of the two-dimensional module is the generating spin-half object. -/
def spinHalfIso :
    (su2 h).functor.obj ((Tilting.project q).obj (Tilting.standard q)) ≅
      (D).spinHalf pos :=
  (su2 h).functor.mapIso ((Tilting.project q).mapIso (oneIso h).symm) ≪≫
    lineIso h ⟨1,by omega⟩

private theorem tensor_equivalent_of_monoidal (m : Nonempty (su2 h).functor.Monoidal) :
    TensorCategory.IsTensorEquivalent ℂ (N) (M) := by
  let : (su2 h).functor.Additive := inferInstanceAs (generators h).comparison.functor.Additive
  let : (su2 h).functor.Linear ℂ := inferInstanceAs ((generators h).comparison.functor.Linear ℂ)
  exact ⟨(su2 h).functor, m.some, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

include h pos hq in
omit [TensorStable (Tilting.qtrace q).relation] in
/-- Tensor equivalence over ℂ, using the tensor product descended from divided powers. -/
theorem su2_tensor_equivalent :
    letI := tensorStable h
    TensorCategory.IsTensorEquivalent ℂ (N) (M) := by
  let := tensorStable h
  exact tensor_equivalent_of_monoidal h (su2_monoidal h pos hq)

/-- The standard unit on the upper half circle in the SU(2) convention. -/
def principal (ℓ : ℕ) : ℂˣ := Units.mk0 (qPhase ℓ 1) (qPhase_ne_zero ℓ 1)

theorem principal_primitive (ℓ : ℕ) : IsPrimitiveRoot ((principal ℓ : ℂ)^2) (ℓ+2) := by
  change IsPrimitiveRoot (qPhase ℓ 1 ^ 2) _
  rw [qPhase_pow]
  exact isPrimitiveRoot_qPhase_two ℓ

theorem principal_val (ℓ : ℕ) : (principal ℓ : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2)) := by
  change qPhase ℓ 1 = _
  unfold qPhase
  push_cast
  congr 1
  ring

include pos in
/-- Precisely the principal parameter and its inverse admit a strong
monoidal structure on this label-preserving comparison. -/
theorem su2_monoidal_iff_parameter :
    Nonempty (su2 h).functor.Monoidal ↔ q = principal ℓ ∨ q = (principal ℓ)⁻¹ := by
  rw [su2_monoidal_iff h pos, ← quantumInteger_two (principal_primitive ℓ) (principal_val ℓ),
    quantumInteger_two_eq_iff h (principal_primitive ℓ)]

/-- The specialization at the SU(2) phase needs only positivity of the level. -/
theorem principal_tensor_equivalent (ℓ : ℕ) (pos : 0 < ℓ) :
    letI := tensorStable (principal_primitive ℓ)
    TensorCategory.IsTensorEquivalent ℂ (Tilting.Quotient (principal ℓ)) (SU2 ℓ) :=
  su2_tensor_equivalent (principal_primitive ℓ) pos (principal_val ℓ)

/-- The inverse phase gives a second specialization with the same tensor category. -/
theorem principal_inv_tensor_equivalent (ℓ : ℕ) (pos : 0 < ℓ) :
    letI := tensorStable (inv_primitive (principal_primitive ℓ))
    TensorCategory.IsTensorEquivalent ℂ (Tilting.Quotient (principal ℓ)⁻¹) (SU2 ℓ) := by
  let u := inv_primitive (principal_primitive ℓ)
  let := tensorStable u
  exact tensor_equivalent_of_monoidal u
    ((su2_monoidal_iff_parameter u pos).mpr (Or.inr rfl))

end CatLib.QuantumSL2.Weyl
