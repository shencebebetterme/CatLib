/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:56:38 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Cyclic
public import CatLib.Models.TambaraYamagami.ParameterClasses
public import CatLib.Models.TambaraYamagami.MarkedClassification
public import Mathlib.Data.ZMod.Aut

/-! # Cyclic Tambara–Yamagami parameters

On a cyclic group every nondegenerate symmetric bicharacter is the
standard cyclic bicharacter scaled by a unit. An isometry acts on that
unit by a square. We keep the original sign convention τ = ε / √n. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open IsNondegenerateBicharacter IsSymmetricBicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The concrete positive square root used by the cyclic models picks
out a canonical bijection with the two signs. -/
def tauEquiv (n : ℕ) [NeZero n] : ℤˣ ≃ {τ : ℂ // (n : ℂ) * τ ^ 2 = 1} := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let f (ε : ℤˣ) : {τ : ℂ // (n : ℂ) * τ ^ 2 = 1} :=
    ⟨cyclicTau n ε,by
      simpa only [ZMod.card] using
        IsParameterPair.card_mul_sq (χ:=cyclicBicharacter n) (τ:=cyclicTau n ε)⟩
  let := Finite.of_equiv ℤˣ (nonempty_scalarEquiv hn).some.symm
  apply Equiv.ofBijective f
  apply (Nat.bijective_iff_injective_and_card f).mpr
  refine ⟨fun a b h => ?_,Nat.card_congr (nonempty_scalarEquiv hn).some.symm⟩
  have w : cyclicTau n a = cyclicTau n b := congrArg Subtype.val h
  have nr : (Real.sqrt n : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  exact Units.ext (Int.cast_injective (α:=ℂ) ((div_left_inj' nr).mp w))

theorem cyclicTau_injective (n : ℕ) [NeZero n] : Function.Injective (cyclicTau n) :=
  fun _ _ h => (tauEquiv n).injective (Subtype.ext h)

namespace Cyclic
variable {n : ℕ} [NeZero n]

/-- Scale the first argument of the standard pairing by a unit. -/
def pairing (u : (ZMod n)ˣ) (a b : ZMod n) : ℂˣ := cyclicBicharacter n (u.val*a) b

theorem pairing_eval (u : (ZMod n)ˣ) (a b : ZMod n) :
    (pairing u a b : ℂ) = ZMod.stdAddChar (u.val*a*b) :=
  coe_cyclicBicharacter_eq_stdAddChar n _ _

instance (u : (ZMod n)ˣ) : IsNondegenerateBicharacter (pairing u) where
  map_add_left a b c := by rw [pairing,mul_add,map_add_left (χ:=cyclicBicharacter n)]; rfl
  map_add_right a b c := map_add_right (χ:=cyclicBicharacter n) _ _ _
  symm a b := Units.ext (by rw [pairing_eval,pairing_eval,mul_right_comm])
  eq_zero_of_forall_eq_one a h := by
    have w := eq_zero_of_forall_eq_one (χ:=cyclicBicharacter n) (u.val*a) h
    simpa using congrArg (fun x : ZMod n => ↑u⁻¹ * x) w

instance (u : (ZMod n)ˣ) (ε : ℤˣ) : IsParameterPair (pairing u) (cyclicTau n ε) where
  card_mul_sq := IsParameterPair.card_mul_sq (χ:=cyclicBicharacter n)

omit [NeZero n] in
private theorem additive (f : ZMod n ≃+ ZMod n) :
    ∃ u : (ZMod n)ˣ, ∀ a, f a = u.val*a := by
  let z := ZMod.AddAutEquivUnits n f
  refine ⟨z.toMul,fun a => ?_⟩
  have t : (ZMod.AddAutEquivUnits n).symm z = f := (ZMod.AddAutEquivUnits n).symm_apply_apply f
  exact (DFunLike.congr_fun t a).symm

theorem exists_pairing (χ : ZMod n → ZMod n → ℂˣ) [IsNondegenerateBicharacter χ] :
    ∃ u : (ZMod n)ˣ, χ = pairing u := by
  let d := dualityEquiv (A:=ZMod n) (k:=ℂ)
  let t := (d ⟨χ,inferInstance⟩).val
  let e := (d ⟨cyclicBicharacter n,inferInstance⟩).val
  let f : ZMod n ≃+ ZMod n := MulEquiv.toAdditive (t.trans e.symm)
  obtain ⟨u,hu⟩ := additive f
  refine ⟨u,?_⟩
  funext a b
  rw [pairing,← hu]
  have w := e.apply_symm_apply (t (Multiplicative.ofAdd a))
  exact (DFunLike.congr_fun w (Multiplicative.ofAdd b)).symm

/-- The parameters specify the tensor model before forgetting its marking. -/
def data (p : (ZMod n)ˣ × ℤˣ) : TensorData (ZMod n) :=
  ⟨pairing p.1,cyclicTau n p.2,inferInstance⟩

theorem data_surjective : Function.Surjective (data (n:=n)) := by
  rintro ⟨χ,τ,h⟩
  obtain ⟨u,rfl⟩ := exists_pairing χ
  obtain ⟨t,w⟩ := (tauEquiv n).surjective ⟨τ,by simpa only [ZMod.card] using h.card_mul_sq⟩
  have e : cyclicTau n t = τ := congrArg Subtype.val w
  subst τ
  exact ⟨(u,t),rfl⟩

/-- Changing the generator multiplies the unit in the pairing by a square.
The two normalizations are inequivalent. -/
theorem orbit_eq_iff (p q : (ZMod n)ˣ × ℤˣ) :
    (data p).orbit = (data q).orbit ↔ p.2 = q.2 ∧ ∃ u : (ZMod n)ˣ, p.1 = q.1 * u^2 := by
  rw [TensorData.orbit_eq_iff]
  constructor
  · rintro ⟨i⟩
    obtain ⟨u,hu⟩ := additive i.equiv
    refine ⟨cyclicTau_injective n i.map_scalar.symm,u,Units.ext ?_⟩
    have w : (pairing p.1 1 1 : ℂ) = pairing q.1 (i.equiv 1) (i.equiv 1) :=
      congrArg Units.val (i.map_pairing 1 1).symm
    rw [pairing_eval,pairing_eval,hu,mul_one,mul_one,mul_one, mul_assoc] at w
    simpa [pow_two] using ZMod.injective_stdAddChar w
  · rintro ⟨s,u,h⟩
    refine ⟨⟨AddAut.mulLeft u,fun a b => Units.ext ?_,congrArg (cyclicTau n) s.symm⟩⟩
    change (pairing q.1 (u.val*a) (u.val*b) : ℂ) = pairing p.1 a b
    rw [pairing_eval,pairing_eval,h,Units.val_mul,Units.val_pow_eq_pow_val]
    congr 1
    ring

theorem classes_bijective (h : ∀ u : (ZMod n)ˣ, u^2 = 1) :
    Function.Bijective (fun p : (ZMod n)ˣ × ℤˣ => (data p).orbit) := by
  constructor
  · intro p q e
    obtain ⟨s,u,v⟩ := (orbit_eq_iff p q).mp e
    rw [h,mul_one] at v
    exact Prod.ext v s
  · intro x
    induction x using Quotient.inductionOn with
    | _ t =>
      obtain ⟨p,rfl⟩ := data_surjective t
      exact ⟨p,rfl⟩

end Cyclic
end CatLib.TambaraYamagami
