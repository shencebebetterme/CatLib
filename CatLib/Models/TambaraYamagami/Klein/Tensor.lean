/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:05:12 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Klein.Forms

/-! # Tensor isometry classes on the Klein four-group

The hyperbolic and diagonal forms each admit the two normalizations
`τ = ±1/2`. The additive isometry in the normal form is retained for
transport of the exchange parameters. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Klein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem card_K : Fintype.card K = 4 := by decide

instance (f : Form) (ε : ℤˣ) : IsParameterPair f.pairing (cyclicTau 4 ε) where
  card_mul_sq := by
    rw [card_K]
    exact (tauEquiv 4 ε).property

/-- The form and sign of the tensor category. -/
abbrev TensorLabel := Form × ℤˣ

def tensorData (p : TensorLabel) : TensorData K :=
  ⟨p.1.pairing,cyclicTau 4 p.2,inferInstance⟩

theorem tensor_normal_form (P : TensorData K) :
    ∃ f : Form, ∃ ε : ℤˣ, Nonempty (ParameterIso P.χ P.τ f.pairing (cyclicTau 4 ε)) := by
  obtain ⟨f,u,h⟩ := form_of_pairing P.χ
  obtain ⟨ε,s⟩ := (tauEquiv 4).surjective
    ⟨P.τ,by simpa only [card_K] using P.pair.card_mul_sq⟩
  exact ⟨f,ε,⟨⟨u,h,congrArg Subtype.val s⟩⟩⟩

theorem tensor_bijective :
    Function.Bijective (fun p : TensorLabel => (tensorData p).orbit) := by
  constructor
  · intro p q h
    obtain ⟨i⟩ := (TensorData.orbit_eq_iff _ _).mp h
    exact Prod.ext (Form.eq_of_isometry i.equiv i.map_pairing)
      (cyclicTau_injective 4 i.map_scalar.symm)
  · intro x
    induction x using Quotient.inductionOn with
    | _ P =>
      obtain ⟨f,ε,h⟩ := tensor_normal_form P
      exact ⟨(f,ε),((TensorData.orbit_eq_iff _ _).mpr h).symm⟩

def tensorLabels : TensorLabel ≃ TensorData.Classes K := Equiv.ofBijective _ tensor_bijective

end CatLib.TambaraYamagami.Klein
