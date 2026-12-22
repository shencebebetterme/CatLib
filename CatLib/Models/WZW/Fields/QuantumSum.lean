/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 15:23:03 +08:00
-/
module

public import CatLib.Models.WZW.Fields.QuantumInteger
public import CatLib.FusionCategory.Dimension.Epimorphism

/-! # Lower bounds from positive sums of quantum integers -/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {t : DynkinType} {d k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "κ" => t.shiftedLevel k
open SlTwo MonoidalCategory Limits

def Realized (m : ℕ) (r : ℝ) : Prop := ∃ Y : SU2 (m-2), fusionFPDim ℂ Y = r

namespace Realized
variable {m a : ℕ} {r s : ℝ}

theorem one : Realized m 1 := ⟨𝟙_ (SU2 (m-2)),fusionFPDim_unit ℂ⟩

theorem integer (lo : 0 < a) (hi : a ≤ m) : Realized m (qint m a) := by
  rcases hi.eq_or_lt with rfl|lt
  · have e : qint a a = 0 := by
      rw [qint,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr lo.ne'),Real.sin_pi,zero_div]
    rw [e]
    let := SimpleClass.fintype ℂ (SU2 (a-2))
    obtain ⟨X,hx⟩ := (show HasZeroObject (SU2 (a-2)) from inferInstance).zero
    exact ⟨X,fusionFPDim_of_isZero ℂ hx⟩
  rw [qint,sine_ratio_label lo lt]
  exact ⟨_,SU2.line_fpDim _ _⟩

theorem add (hr : Realized m r) (hs : Realized m s) : Realized m (r+s) := by
  obtain ⟨X,rfl⟩ := hr
  obtain ⟨Y,rfl⟩ := hs
  let : HasFiniteBiproducts (SU2 (m-2)) := Abelian.hasFiniteBiproducts
  let := SimpleClass.fintype ℂ (SU2 (m-2))
  exact ⟨X ⊞ Y,fusionFPDim_bicone ℂ (BinaryBiproduct.bicone X Y) biprod.total⟩

theorem lower (lo : 1 < a) (hi : a+1 < m) (hr : Realized m r)
    (K : IntermediateField ℚ ℂ) (h : ((qint m a + r : ℝ) : ℂ)^2 ∈ K) :
    realField m ≤ K := by
  obtain ⟨X,hx⟩ := integer (by omega : 0 < a) (by omega : a ≤ m)
  obtain ⟨Y,hy⟩ := hr
  let : HasFiniteBiproducts (SU2 (m-2)) := Abelian.hasFiniteBiproducts
  let := SimpleClass.fintype ℂ (SU2 (m-2))
  let D := dimensionSubcategory (C := SU2 (m-2)) ℂ K
  let i : X ⟶ X ⊞ Y := biprod.inl
  let := MultiringCategory.mono_tensorHom ℂ i i
  have p : D.property ((X ⊞ Y) ⊗ (X ⊞ Y)) := by
    unfold D
    rw [dimensionSubcategory_iff,fusionFPDim_tensor,
      fusionFPDim_bicone ℂ (BinaryBiproduct.bicone X Y) biprod.total,hx,hy,← sq,Complex.ofReal_pow]
    exact h
  have g := (dimensionSubcategory_iff ℂ K _).mp (D.property.prop_of_mono (i ⊗ₘ i) p)
  rw [fusionFPDim_tensor,hx,← sq,Complex.ofReal_pow] at g
  rw [← sine_ratio_sq_field lo hi]
  exact adjoin_simple_le_iff.mpr g

end Realized
end CatLib.WZW
