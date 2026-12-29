/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:19:21 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicFieldCharacters
public import CatLib.NumberTheory.FixedField

/-! # Descent of the cyclotomic level from a Galois quotient

A field whose Galois quotient factors through a smaller modulus lies
in the corresponding cyclotomic field. The converse restriction map is
provided by `cyclotomic_restriction_to_real_field`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false

theorem cyclotomic_level_of_kernel {N m : ℕ} [NeZero N] (d : m ∣ N)
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ N)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (π : (ZMod N)ˣ →* (K ≃ₐ[ℚ] K))
    (lift : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ), τ ζ = ζ ^ (u : ZMod N).val →
      ∀ x : K, (π u x : ℂ) = τ x)
    (ker : ∀ u : (ZMod N)ˣ, ZMod.unitsMap d u = 1 → π u = 1) :
    ∃ z : ℂ, IsPrimitiveRoot z m ∧ K ≤ ℚ⟮z⟯ := by
  let z := ζ ^ (N / m)
  have hm := Nat.pos_of_dvd_of_pos d (NeZero.pos _)
  have root : IsPrimitiveRoot z m :=
    prim.pow (NeZero.pos N) (Nat.div_mul_cancel d).symm
  refine ⟨z, root, fun x hx => ?_⟩
  have ha : ℚ⟮z⟯ ≤ algebraicClosure ℚ ℂ := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨⟩
    exact mem_algebraicClosure_iff'.mpr ((root.isIntegral hm).tower_top (A := ℚ))
  apply mem_of_fixed_complex _ ha
    (mem_algebraicClosure_iff'.mpr
      ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x, hx⟩ : K)).map K.val))
  intro τ fix
  let u := prim.autToPow ℚ τ.toRatAlgEquiv
  have pow : τ ζ = ζ ^ (u : ZMod N).val := (prim.autToPow_spec ℚ τ.toRatAlgEquiv).symm
  have eq : z ^ (u : ZMod N).val = z ^ 1 := by
    rw [pow_one]
    apply Eq.trans _ (fix z (mem_adjoin_simple_self ℚ z))
    dsimp only [z]
    rw [map_pow, pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have same : ZMod.unitsMap d u = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_val, ← ZMod.natCast_val, Units.val_one, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff, root.eq_orderOf]
    have ord : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, root.pow_eq_one⟩
    exact ord.pow_eq_pow_iff_modEq.mp eq
  have eqx := lift u τ.toRatAlgEquiv pow ⟨x, hx⟩
  rw [ker u same] at eqx
  exact eqx.symm

/-- In the maximal real subfield at the odd prime `2m+1`, label the
automorphisms by the powers from one to `m`. -/
theorem real_prime_power_labels {m : ℕ} (prime : Nat.Prime (2 * m + 1))
    {ζ : ℂ} (prim : IsPrimitiveRoot ζ (2 * m + 1))
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (deg : Module.finrank ℚ K = m) (inc : K ≤ ℚ⟮ζ⟯)
    (real : ∀ x : K, (starRingEnd ℂ) (x : ℂ) = x) :
    ∃ (σ : Fin m → ℂ ≃ₐ[ℚ] ℂ) (e : Fin m ≃ (K ≃ₐ[ℚ] K)),
      (∀ i, σ i ζ = ζ ^ (i.val + 1)) ∧ ∀ i (x : K), σ i x = (e i x : ℂ) := by
  let p := 2 * m + 1
  let : Fact (Nat.Prime p) := ⟨prime⟩
  have cop (i : Fin m) : p.Coprime (i.val + 1) :=
    Nat.coprime_of_lt_prime (by omega) (by omega) prime
  let u (i : Fin m) := ZMod.unitOfCoprime (i.val + 1) (cop i).symm
  have val (i : Fin m) : (u i : ZMod p).val = i.val + 1 :=
    ZMod.val_cast_of_lt (by omega)
  have cover (v : (ZMod p)ˣ) : ∃ i : Fin m, v = u i ∨ v = -u i := by
    have small (w : (ZMod p)ˣ) (b : (w : ZMod p).val ≤ m) : ∃ i, w = u i := by
      have pos : (w : ZMod p).val ≠ 0 :=
        fun h => w.ne_zero (ZMod.val_injective p (by simp [h]))
      refine ⟨⟨(w : ZMod p).val - 1, by omega⟩, Units.ext (ZMod.val_injective p ?_)⟩
      rw [val]
      dsimp
      omega
    by_cases b : (v : ZMod p).val ≤ m
    · obtain ⟨i, hi⟩ := small v b
      exact ⟨i, Or.inl hi⟩
    · have : NeZero (v : ZMod p) := ⟨v.ne_zero⟩
      obtain ⟨i, hi⟩ := small (-v) (by
        rw [Units.val_neg, ZMod.val_neg_of_ne_zero]
        omega)
      exact ⟨i, Or.inr (neg_eq_iff_eq_neg.mp hi)⟩
  obtain ⟨π, onto, even, lift⟩ := cyclotomic_restriction_to_real_field prim K inc real
  have onto' : Function.Surjective (fun i => π (u i)) := by
    intro g
    obtain ⟨v, rfl⟩ := onto g
    obtain ⟨i, h | h⟩ := cover v
    · exact ⟨i, congrArg π h.symm⟩
    · exact ⟨i, by rw [h, ← neg_one_mul, map_mul, even, one_mul]⟩
  let := Fintype.ofFinite (K ≃ₐ[ℚ] K)
  have eq : Fintype.card (Fin m) = Fintype.card (K ≃ₐ[ℚ] K) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, deg]
  let e := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto', eq⟩)
  choose σ power using fun i => CyclotomicProjection.power_automorphism prime.pos (cop i)
  refine ⟨σ, e, fun i => power i _ prim.pow_eq_one, fun i x => ?_⟩
  exact (lift (u i) (σ i) (by rw [val]; exact power i _ prim.pow_eq_one) x).symm

end CatLib
