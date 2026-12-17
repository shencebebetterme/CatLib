/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:23:46 +08:00
-/
import CatLib.GroupTheory.UnitarySinger
import CatLib.GroupTheory.SymplecticArithmetic

open CatLib Matrix Subgroup

variable {F : Type*} [Field F] [Finite F] [StarRing F] {Q d n : ℕ}
    (hq : 2 ≤ Q) (card : Nat.card F = Q^2) (star_pow : ∀ x : F, star x = x^Q)
    (hd : 3 ≤ d) (odd : Odd d) (dn : d ≤ n)

include hq card star_pow hd odd dn

example {p : ℕ} (hp : p.Prime) (ord : ∀ i : ℕ, p ∣ Q^i - 1 ↔ 2*d ∣ i) :
    ∃ (T : Type) (_ : CommGroup T) (_ : Finite T) (_ : IsCyclic T) (_ : IsPGroup p T)
      (m : ℕ) (f : T →* (specialUnitaryGroup (Fin n) F ⧸ center (specialUnitaryGroup (Fin n) F))),
      ¬ p ∣ m ∧ Q^(2*d) - 1 = m * Nat.card T ∧ Function.Injective f := by
  obtain ⟨T, _, _, _, hT, m, f, cop, size, inj, central⟩ :=
    CatLib.Unitary.exists_singer_subgroup hq card star_pow hd odd dn hp ord
  refine ⟨T, inferInstance, inferInstance, inferInstance, hT, m,
    (QuotientGroup.mk' _).comp f, cop, size, ?_⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro t ht
  exact mem_bot.mpr (central t ((QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp ht)))

example (prime : d.Prime) (exc : 2 < Q ∨ 3 < d) :
    ∃ p : ℕ, p.Prime ∧ ∃ x : specialUnitaryGroup (Fin n) F, orderOf x = p ∧
      x ∉ center (specialUnitaryGroup (Fin n) F) := by
  obtain ⟨p,hp,_,_,ord⟩ := SymplecticPrime.twice_prime_order hq prime odd exc
  exact ⟨p,hp,CatLib.Unitary.exists_noncentral_singer hq card star_pow hd odd dn hp ord⟩

open CatLib.Unitary
#print axioms singerPair_add
#print axioms singerPair_smul
#print axioms singerPair_nondegenerate
#print axioms singerPair_isometry
#print axioms singerPair_hermitian
#print axioms scalar_eq_one_of_coprime
#print axioms central_off_diagonal
#print axioms central_eq_one_of_coprime
#print axioms pairing_eq_sum_of_orthonormal
#print axioms leftMulMatrix_unitary
#print axioms norm_one_of_prime_power
#print axioms exists_singer_subgroup
#print axioms exists_noncentral_singer
