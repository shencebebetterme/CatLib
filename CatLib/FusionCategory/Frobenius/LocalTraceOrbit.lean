/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:25:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTracePair
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-! # The restricted orbit of a simple block object

Burciu–Palcoux 2612.01644v2, Theorem 1.4. The objects of EJ are the
retracts of products W ⊗ J for W in E. This definition works also when
the two supporting unit summands coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory FusionCenter BlockMorita
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Orbit
variable {A : Type*} [Category* A] [MonoidalCategory A] (E : ObjectProperty A) (J : A)

/-- The full summand-closed orbit EJ. -/
def orbit : ObjectProperty A := fun K => ∃ W, E W ∧ Nonempty (Retract K (W ⊗ J))

instance : (orbit E J).IsStableUnderRetracts where
  of_retract {K L} r h := by
    obtain ⟨W, hw, ⟨s⟩⟩ := h
    exact ⟨W, hw, ⟨r.trans s⟩⟩

theorem forward (W : A) (h : E W) : orbit E J (W ⊗ J) := ⟨W, h, ⟨Retract.refl _⟩⟩

variable {E J} {U V Y : A} {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

theorem orbit_mem (hu : E U) (hj : block u v J) : orbit E J J := by
  let : IsIso (u.i ▷ J) := hj.1
  exact ⟨U, hu, ⟨Retract.ofIso (asIso (u.i ▷ J) ≪≫ λ_ J).symm⟩⟩

theorem orbit_supported (he : E ≤ block u u) (hj : block u v J) :
    orbit E J ≤ block u v := by
  rintro K ⟨W, hw, ⟨r⟩⟩
  exact block_of_retract u v r (tensor_mem_block u v (he W hw).1 hj.2)

variable [ObjectProperty.TensorLE E E E]

/-- Multiplication by E preserves the orbit. -/
instance : ObjectProperty.TensorLE E (orbit E J) (orbit E J) where
  prop_tensor W K hw hk := by
    obtain ⟨Z, hz, ⟨r⟩⟩ := hk
    exact ⟨W ⊗ Z, ObjectProperty.prop_tensor hw hz,
      ⟨(r.map (tensorLeft W)).trans (Retract.ofIso (α_ W Z J).symm)⟩⟩

variable [E.IsStableUnderRetracts]

/-- Multiplication by the opposite object lands back in E. -/
theorem back (h : E (J ⊗ Y)) (K : A) (hk : orbit E J K) : E (K ⊗ Y) := by
  obtain ⟨W, hw, ⟨r⟩⟩ := hk
  exact E.prop_of_retract ((r.map (tensorRight Y)).trans (Retract.ofIso (α_ W J Y)))
    (ObjectProperty.prop_tensor hw h)

end Orbit

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V J Y K : A} [Simple U] [Simple V]
    {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

/-- A nonzero right loop gives a splitting of the restricted counit.
This step uses simplicity of J but does not require K to be simple. -/
def splitRight [Simple J] (hj : block u v J) (hk : column v K)
    (a : ExactPairing J Y) (b : ExactPairing Y J) : Retract K ((K ⊗ Y) ⊗ J) where
  i := (@tensorRightAdjunction A _ _ Y J b).unit.app K
  r := (unitComponent ℂ v (End.of (b.coevaluation' ≫ a.evaluation')))⁻¹ •
    (@tensorRightAdjunction A _ _ J Y a).counit.app K
  retract := by
    have nz := right_ne_zero_of_mul (blockPairingNorm_ne_zero ℂ u v a b hj)
    rw [Linear.comp_smul, loop, rightUnitAction_of_column ℂ v hk, smul_smul,
      inv_mul_cancel₀ nz, one_smul]

variable {E : ObjectProperty A} [ObjectProperty.TensorLE E E E] [E.IsStableUnderRetracts]

/-- A membership test for EJ via KJ*. -/
theorem orbit_iff [Simple J] (hj : block u v J) (hk : column v K)
    (a : ExactPairing J Y) (b : ExactPairing Y J) (h : E (J ⊗ Y)) :
    orbit E J K ↔ E (K ⊗ Y) :=
  ⟨back h K, fun e => ⟨K ⊗ Y, e, ⟨splitRight hj hk a b⟩⟩⟩

/-- The trace agreement of Theorem 1.4. The two adjunctions are the
restrictions of the ambient ones. No condition on equality of U and V
is needed. -/
theorem trace_orbit (he : E ≤ block u u) (hj : block u v J) (h : E (J ⊗ (Jᘁ : A)))
    (s : J ≅ (doubleDual A).obj J) :
    ∃ (d : tensor (forward E J) ⊣ tensor (back h))
      (e : tensor (back h) ⊣ tensor (forward E J)) (l r : ℂ),
      d.unit ≫ e.counit = l • 𝟙 (𝟭 E.FullSubcategory) ∧
      e.unit ≫ d.counit = r • 𝟙 (𝟭 (orbit E J).FullSubcategory) ∧
      l * r = blockNormOfIso ℂ u v s :=
  ⟨_, _, adj_trace (forward E J) (back h) u v (HasRightDual.exact (X := J)) (reversePairing s)
    (fun W hw => (he W hw).2) (fun K hk => (orbit_supported he hj K hk).2)⟩

end CatLib.Frobenius.LocalTrace
