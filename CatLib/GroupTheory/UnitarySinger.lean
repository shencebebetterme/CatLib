/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:23:11 +08:00
-/
module

public import CatLib.GroupTheory.PSLPrimeField
public import CatLib.GroupTheory.UnitaryBasis
public import CatLib.GroupTheory.UnitaryForm
public import CatLib.GroupTheory.UnitarySingerCenter
public import CatLib.GroupTheory.UnitarySingerMatrix
public import Mathlib.GroupTheory.Sylow

/-! # A Singer subgroup in the special unitary group

Let the order of Q modulo p be 2d with d odd and at least three.
The entire Sylow p-subgroup of the multiplicative group of the degree d
extension of the field of order Q² is unitary for the Hermitian trace
pairing. Its determinant and its intersection with the center are trivial.
Extending by the identity realizes it in every dimension at least d.
-/

public section
namespace CatLib.Unitary

open Matrix
open scoped Matrix

variable {Q d n p : ℕ}

/-- In the quadratic extension of a field of order q, the p-elements have
norm one whenever p does not divide q−1. -/
theorem norm_one_of_prime_power {E : Type*} [Field E] [Finite E] {q : ℕ}
    (card : Nat.card E = q^2) (cop : p.Coprime (q - 1))
    {t : Eˣ} {a : ℕ} (h : t^(p^a) = 1) : (t : E)^q * t = 1 := by
  have div := orderOf_dvd_natCard t
  rw [Nat.card_units, card, show q^2 - 1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1] at div
  have cp := Nat.Coprime.of_dvd_left (orderOf_dvd_of_pow_eq_one h) (cop.pow_left a)
  rw [← pow_succ, ← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.mp
    (cp.dvd_of_dvd_mul_right div), Units.val_one]

variable {F : Type*} [Field F] [Finite F] [StarRing F]
    (hq : 2 ≤ Q) (card : Nat.card F = Q^2) (star_pow : ∀ x : F, star x = x^Q)
    (hd : 3 ≤ d) (odd : Odd d) (dn : d ≤ n) (hp : p.Prime)
    (ord : ∀ i : ℕ, p ∣ Q^i - 1 ↔ 2*d ∣ i)

include hq card star_pow hd odd dn hp ord

/-- The p-part of the Singer subgroup embeds faithfully into both SU and its
central quotient. The factor m accounts for the other prime powers in |Eˣ|. -/
theorem exists_singer_subgroup :
    ∃ (T : Type) (_ : CommGroup T) (_ : Finite T) (_ : IsCyclic T) (_ : IsPGroup p T)
      (m : ℕ) (f : T →* specialUnitaryGroup (Fin n) F),
      ¬ p ∣ m ∧ Q^(2*d) - 1 = m * Nat.card T ∧ Function.Injective f ∧
      ∀ t, f t ∈ Subgroup.center (specialUnitaryGroup (Fin n) F) → t = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have base : p.Coprime (Nat.card F - 1) := by
    rw [card, hp.coprime_iff_not_dvd, ord]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have half : p.Coprime (Q^d - 1) := by
    rw [hp.coprime_iff_not_dvd, ord]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨E, _, _, _, _, dim, size⟩ :=
    PSLPrime.exists_extension F (show 0 < d by omega)
  rw [card, ← pow_mul] at size
  have square : Nat.card E = (Q^d)^2 := by rw [size, ← pow_mul, mul_comm d]
  have herm := singerPair_hermitian card star_pow odd size
  obtain ⟨b, ortho⟩ := exists_orthonormal_basis hq card star_pow (singerPair F Q d)
    singerPair_add singerPair_smul herm singerPair_nondegenerate dim
  obtain ⟨T⟩ := Sylow.nonempty (G := Eˣ) (p := p)
  let ρ : T →* Matrix (Fin d) (Fin d) F :=
    (Algebra.leftMulMatrix b).toMonoidHom.comp ((Units.coeHom E).comp T.1.subtype)
  have inj : Function.Injective ρ := fun _ _ e =>
    Subtype.ext (Units.ext (Algebra.leftMulMatrix_injective b e))
  have det (t : T) : (ρ t).det = 1 := by
    obtain ⟨a, ha⟩ := T.2 t
    apply scalar_eq_one_of_coprime (pow_pos hp.pos a) (base.pow_left a)
    rw [← det_pow, ← map_pow, ha, map_one, det_one]
  have pres (t : T) : (ρ t)ᴴ * ρ t = 1 := by
    obtain ⟨a, ha⟩ := T.2 t
    have pow : t.val^(p^a) = 1 := congrArg T.1.subtype ha
    exact leftMulMatrix_unitary herm b ortho (norm_one_of_prime_power square half pow)
  obtain ⟨f,hf⟩ := exists_special_of_le (show Nat.card (Fin d) ≤ n by simpa using dn)
    ρ inj det 1 isUnit_one (fun t => by simpa using pres t)
  refine ⟨T, inferInstance, inferInstance, inferInstance, T.2, T.1.index, f,
    T.not_dvd_index, ?_, hf, ?_⟩
  · rw [T.1.index_mul_card, Nat.card_units, size]
  intro t ht
  obtain ⟨a, ha⟩ := T.2 t
  apply hf
  rw [map_one]
  exact central_eq_one_of_coprime hq card star_pow (hd.trans dn) ht (pow_pos hp.pos a)
    (base.pow_left a) (by rw [← map_pow, ha, map_one])

/-- In particular, a noncentral element of order p exists. -/
theorem exists_noncentral_singer :
    ∃ x : specialUnitaryGroup (Fin n) F, orderOf x = p ∧
      x ∉ Subgroup.center (specialUnitaryGroup (Fin n) F) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, _, _, _, _, m, f, cop, eq, inj, center⟩ :=
    exists_singer_subgroup hq card star_pow hd odd dn hp ord
  have div := (ord (2*d)).mpr dvd_rfl
  rw [eq] at div
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' p ((hp.dvd_mul.mp div).resolve_left cop)
  refine ⟨f t, (orderOf_injective f inj t).trans ht, fun h => hp.ne_one ?_⟩
  rw [← ht, center t h, orderOf_one]

end CatLib.Unitary
