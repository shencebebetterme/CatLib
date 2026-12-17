/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:37:06 +08:00
-/
module

public import CatLib.Modular.GaloisPermutation

/-! # Galois parity for modular invariants

Coste–Gannon, *Remarks on Galois symmetry in rational conformal field
theories* (1994). Commutation with the Hopf matrix suffices. Neither a
translation relation nor a vacuum normalization of the invariant is required.
-/

@[expose] public section
namespace CatLib
open CategoryTheory

section Matrix

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- If the columns of `S` transform by `σ(Sᵢⱼ) = wⱼ Sᵢ,π(j)`, each
`σ`-fixed matrix `Z` commuting with `S` satisfies
`w i * Z i j = w j * Z (π i) (π j)`. -/
theorem galois_commutant_entry {S : Matrix I I k} (invertible : IsUnit S)
    (σ : k ≃+* k) (π : Equiv.Perm I) (w : I → k)
    (move : ∀ j i, σ (S i j) = w j * S i (π j))
    {Z : Matrix I I k} (fixed : ∀ i j, σ (Z i j) = Z i j) (h : Commute S Z) (i j : I) :
    w i * Z i j = w j * Z (π i) (π j) := by
  let G := Matrix.of fun a b => if a = π b then w b else 0
  have col (A : Matrix I I k) (a b : I) : (A * G) a b = w b * A a (π b) := by
    simp [Matrix.mul_apply, G, mul_ite, mul_comm]
  have row (a b : I) : (G * Z) (π a) b = w a * Z a b := by
    simp [Matrix.mul_apply, G, π.injective.eq_iff, ite_mul]
  have g : σ.toRingHom.mapMatrix S = S * G := by
    ext a b
    rw [col]
    exact move b a
  have f : σ.toRingHom.mapMatrix Z = Z := by
    ext a b
    exact fixed a b
  have commute : G * Z = Z * G := by
    apply invertible.mul_left_cancel
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.eq, Matrix.mul_assoc Z S, ← g]
    have e := congrArg σ.toRingHom.mapMatrix h.eq
    rwa [map_mul, map_mul, f] at e
  rw [← row, commute, col]

/-- Positive couplings force equal signs. Under a signed permutation
relation `ε * m = η * n`, natural coefficients satisfy `m = n`. -/
theorem nat_eq_of_signed_eq [CharZero k] {ε η : k} (a : ε = 1 ∨ ε = -1)
    (b : η = 1 ∨ η = -1) {m n : ℕ} (e : ε * (m : k) = η * (n : k)) :
    m = n ∧ (m ≠ 0 → ε = η) := by
  have opposite (h : (m : k) = -(n : k)) : m = 0 ∧ n = 0 := by
    have z : m + n = 0 := Nat.cast_injective (R := k) (by rw [Nat.cast_add, h, neg_add_cancel, Nat.cast_zero])
    omega
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;>
    simp only [one_mul, neg_mul, neg_inj] at e
  · exact ⟨Nat.cast_injective (R := k) e, fun _ => rfl⟩
  · obtain ⟨rfl,rfl⟩ := opposite e
    simp
  · obtain ⟨rfl,rfl⟩ := opposite (neg_eq_iff_eq_neg.mp e)
    simp
  · exact ⟨Nat.cast_injective (R := k) e, fun _ => rfl⟩

end Matrix

namespace FusionCenter
open scoped Classical

/-- For a modular ribbon category, the signed Galois action on `s = S / δ`
preserves every natural matrix `Z` commuting with `S`. Moreover
`Z i j ≠ 0` forces `ε i = ε j` for every field automorphism. -/
theorem ribbon_galois_parity (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k) {δ : k}
    (hδ : δ ^ 2 = ∑ a, ribbonSimpleDimensionOver k r a ^ 2) (σ : k ≃+* k) :
    ∃ π : Equiv.Perm (SimpleClass C), ∃ ε : SimpleClass C → k,
      (∀ a, ε a = 1 ∨ ε a = -1) ∧
      (∀ a i, σ (r.sMatrix k i a / δ) = ε a * (r.sMatrix k i (π a) / δ)) ∧
      ∀ Z : Matrix (SimpleClass C) (SimpleClass C) ℕ, Commute (r.sMatrix k) (Z.map (Nat.cast : ℕ → k)) →
        ∀ i j, Z i j = Z (π i) (π j) ∧ (Z i j ≠ 0 → ε i = ε j) := by
  obtain ⟨π, ε, sign, move⟩ := ribbon_galois_signed_permutation k r hm hδ σ
  have nz : δ ≠ 0 := fun h => ribbonGlobalDimension_ne_zero_over k r hm
    (hδ.symm.trans (by simp [h]))
  let c := σ δ / δ
  have nc : c ≠ 0 := div_ne_zero ((map_ne_zero σ).mpr nz) nz
  have scale (a i) : σ (r.sMatrix k i a) = c * ε a * r.sMatrix k i (π a) := by
    have h := move a i
    rw [map_div₀, div_eq_iff ((map_ne_zero σ).mpr nz)] at h
    rw [h]
    dsimp only [c]
    ring
  refine ⟨π, ε, sign, move, fun Z h i j => ?_⟩
  have e := galois_commutant_entry (isUnit_sMatrix_over k r hm) σ π (fun a => c * ε a)
    scale (fun x y => map_natCast σ (Z x y)) h i j
  rw [mul_assoc, mul_assoc] at e
  exact nat_eq_of_signed_eq (sign i) (sign j) (mul_left_cancel₀ nc e)

end FusionCenter
end CatLib
