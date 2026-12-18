/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:37:11 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.OddClassification

/-! # Removing a common phase by parity of the zero fiber -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

variable [Fintype A] [Fintype B]

/-- For an even function on an odd group the only value attained
an odd number of times is its value at zero. -/
theorem fiber_parity (odd : Odd (Fintype.card A)) (f : A → ℂ) (sym : ∀ x, f (-x) = f x)
    (c : ℂ) :
    ((Finset.univ.filter (fun a => f a = c)).card : ZMod 2) = if f 0 = c then 1 else 0 := by
  let s := Finset.univ.filter (fun a => f a = c)
  have e : ∑ _x ∈ s.erase 0, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => -x) (by intros; decide) ?_ ?_ (by simp)
    · intro x hx _ he
      have t : 2 • x = 0 := by rw [two_nsmul]; exact (congrArg (· + x) he.symm).trans (neg_add_cancel x)
      have z : Fintype.card A • x = 0 := card_nsmul_eq_zero
      obtain ⟨j,hj⟩ := odd
      rw [hj,add_smul,one_smul,mul_comm 2,mul_smul,t,smul_zero,zero_add] at z
      exact (Finset.mem_erase.mp hx).1 z
    · intro x hx
      simpa [s,sym] using hx
  change (s.card : ZMod 2) = _
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at e
  split
  · rename_i p
    have h : (0 : A) ∈ s := by simp [s,p]
    rw [← Finset.card_erase_add_one h,Nat.cast_add,e,zero_add,Nat.cast_one]
  · rename_i p
    rwa [Finset.erase_eq_of_notMem (show (0 : A) ∉ s by simp [s,p])] at e

theorem phase_eq (odd : Odd (Fintype.card A)) (odd' : Odd (Fintype.card B))
    (f : A → ℂ) (g : B → ℂ) (s : ∀ x, f (-x) = f x) (t : ∀ x, g (-x) = g x)
    (h : ∀ j : ℕ, (∑ a, f a ^ j) = ∑ b, g b ^ j) : f 0 = g 0 := by
  have eq := congrArg (Nat.cast : ℕ → ZMod 2) (count_eq f g h (g 0))
  rw [fiber_parity odd f s,fiber_parity odd' g t,ite_eq_left rfl] at eq
  by_contra u
  rw [ite_eq_right u] at eq
  exact zero_ne_one eq

variable [IsNondegenerateBicharacter χ] [IsNondegenerateBicharacter ψ]

def scaled (u : ℂ) (d : ℕ) (a : A) : ℂ := u * ((χ a a : ℂ) ^ d)⁻¹

omit [Fintype A] in
theorem scaled_symm (u : ℂ) (d : ℕ) (a : A) : scaled χ u d (-a) = scaled χ u d a := by
  rw [scaled,scaled,IsSymmetricBicharacter.map_neg_left (χ := χ),
    IsSymmetricBicharacter.map_neg_right (χ := χ),inv_inv]

omit [Fintype A] in
theorem scaled_zero (u : ℂ) (d : ℕ) : scaled χ u d 0 = u := by
  simp [scaled,IsSymmetricBicharacter.map_zero_left (χ := χ)]

theorem scaled_moment {m d : ℕ} (kill : ∀ a : A, m • a = 0)
    (u : ℂ) (j : ℕ) (i : ℕ) (e : m ∣ d*j+i) :
    ∑ a, scaled χ u d a ^ j = u^j * moment χ i := by
  unfold moment gauss
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have p : (χ a a : ℂ) ^ (d*j+i) = 1 := by
    obtain ⟨l,hl⟩ := e
    rw [hl,← Units.val_pow_eq_pow_val,pow_mul,← nsmul_left χ,kill,
      IsSymmetricBicharacter.map_zero_left (χ := χ),one_pow,Units.val_one]
  rw [pow_add] at p
  rw [scaled,mul_pow,inv_pow,← pow_mul,inv_eq_of_mul_eq_one_right p]

theorem scaled_classification (odd : Odd (Fintype.card A)) (odd' : Odd (Fintype.card B))
    {m d : ℕ} [NeZero m] (cop : m.Coprime d) (kill : ∀ a : A, m • a = 0) (kill' : ∀ b : B, m • b = 0)
    {u v : ℂ} (ne : u ≠ 0)
    (h : ∀ j : ℕ, (∑ a, scaled χ u d a ^ j) = ∑ b, scaled ψ v d b ^ j) :
    Isometric χ ψ := by
  have p := phase_eq odd odd' _ _ (scaled_symm χ u d) (scaled_symm ψ v d) h
  rw [scaled_zero,scaled_zero] at p
  subst v
  apply odd_classification χ ψ odd
  intro i
  obtain ⟨j,hj⟩ : ∃ j : ℕ, m ∣ d*j+i := by
    let w := -(d : ZMod m)⁻¹ * (i : ZMod m)
    refine ⟨w.val,?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    unfold w
    rw [← mul_assoc,mul_neg,ZMod.coe_mul_inv_eq_one _ cop.symm,neg_mul,one_mul,neg_add_cancel]
  have z := h j
  rw [scaled_moment χ kill _ j i hj,scaled_moment ψ kill' _ j i hj] at z
  exact mul_left_cancel₀ (pow_ne_zero _ ne) z

end CatLib.Bicharacter
