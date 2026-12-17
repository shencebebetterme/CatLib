/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Gram

/-! # The four simple constituents of induction of the unit

A column of the restriction matrix times an eigenvector of its Gram
is an eigenvector of the opposite Gram. The latter has the modular
matrix as its diagonalizing matrix. The four distinct nonzero eigenvalues
use the full rank, so each eigenvector singles out one modular column.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux
open scoped ComplexOrder

/-- The restriction and modular matrices of a rank-seven category,
with the relations used in the spectral argument. -/
structure Data (L : Type*) [Fintype L] where
  u : L
  r : L → Fin 7 → ℕ
  S : Matrix L L ℂ
  gram : ∀ i j, ∑ b, r b i * r b j = G i j
  symm : ∀ i j, S i j = S j i
  orth : ∀ i j, ∑ k, conj (S k i) * S k j = if i = j then 1 else 0
  spec : ∀ i j, ∑ b, (r i b : ℂ) * r j b =
    ∑ k, conj (S i k) * S j k / S u k * r k 0
  unit : ∀ i, r u i = if i = 0 then 1 else 0
  fixed : ∀ i, ∑ k, S i k * r k 0 = (r i 0 : ℂ)

namespace Data
variable {L : Type*} [Fintype L] (d : Data L)

def R : Matrix L (Fin 7) ℂ := Matrix.of fun i j => (d.r i j : ℂ)
def q (i : L) := d.S d.u i
def m (i : L) := d.r i 0
def eigen (i : L) := (d.m i : ℂ) / d.q i
def E := d.Sᴴ * d.R * W

theorem gram_left : d.Rᴴ * d.R = G.map (Nat.castRingHom ℂ) := by
  ext i j
  simp only [R,Matrix.mul_apply,Matrix.of_apply,Matrix.conjTranspose_apply,Matrix.map_apply,
    Nat.coe_castRingHom,Complex.star_def,Complex.conj_natCast,← Nat.cast_mul,← Nat.cast_sum,d.gram]

theorem gram_right : d.R * d.Rᴴ = d.S * diagonal d.eigen * d.Sᴴ := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [R,Matrix.of_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.conj_natCast,Matrix.mul_diagonal,d.spec,eigen,q,m]
  rw [show (∑ k, conj (d.S i k) * d.S j k / d.S d.u k * d.r k 0) =
      ∑ k, conj (d.S j k) * d.S i k / d.S d.u k * d.r k 0 by
    rw [← d.spec,← d.spec]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unitary : d.Sᴴ * d.S = 1 := by
  ext i j
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply] using d.orth i j

theorem unitary' : d.S * d.Sᴴ = 1 := mul_eq_one_comm.mp d.unitary

theorem support_card : Fintype.card {i // d.eigen i ≠ 0} ≤ 4 := by
  have h : diagonal d.eigen = d.Sᴴ * (d.R * d.Rᴴ) * d.S := by
    rw [d.gram_right,← Matrix.mul_assoc,← Matrix.mul_assoc,d.unitary,Matrix.one_mul,
      Matrix.mul_assoc,d.unitary,Matrix.mul_one]
  rw [← rank_diagonal,h]
  have hR : d.R.rank ≤ 4 := by
    rw [← rank_conjTranspose_mul_self,d.gram_left]
    exact gram_rank
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    ((rank_mul_le_left _ _).trans hR))

theorem S_E : d.S * d.E = d.R * W := by
  rw [E,← Matrix.mul_assoc,← Matrix.mul_assoc,d.unitary',Matrix.one_mul]

theorem unit_E (j : Fin 4) : (d.S * d.E) d.u j = W 0 j := by
  rw [d.S_E,Matrix.mul_apply]
  simp [R,d.unit,ite_mul]

theorem eigen_E (i : L) (j : Fin 4) (h : d.E i j ≠ 0) : d.eigen i = value j := by
  have e : diagonal d.eigen * d.E = d.E * diagonal value := by
    calc
      _ = d.Sᴴ * (d.R * d.Rᴴ) * (d.R * W) := by
        rw [d.gram_right,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,d.unitary,Matrix.one_mul]
        simp only [E,Matrix.mul_assoc]
      _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc d.Rᴴ,d.gram_left,W_eigen]
        simp only [E,Matrix.mul_assoc]
  have v := congrArg (fun A : Matrix L (Fin 4) ℂ => A i j) e
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at v
  exact mul_right_cancel₀ h (v.trans (mul_comm _ _))

theorem exists_E (j : Fin 4) : ∃ i, d.E i j ≠ 0 := by
  by_contra! h
  exact W_ne j (by rw [← d.unit_E,Matrix.mul_apply]; simp [h])

def pick (j : Fin 4) := (d.exists_E j).choose

theorem pick_ne (j : Fin 4) : d.E (d.pick j) j ≠ 0 := (d.exists_E j).choose_spec

theorem pick_value (j : Fin 4) : d.eigen (d.pick j) = value j := d.eigen_E _ _ (d.pick_ne j)

theorem pick_injective : Function.Injective d.pick := by
  intro i j e
  apply value_injective
  rw [← d.pick_value,← d.pick_value,e]

theorem support (i : L) (h : d.eigen i ≠ 0) : ∃ j, d.pick j = i := by
  let p : Fin 4 → {i // d.eigen i ≠ 0} :=
    fun j => ⟨d.pick j,by rw [d.pick_value]; exact value_ne _⟩
  have inj : Function.Injective p := fun _ _ e => d.pick_injective (congrArg Subtype.val e)
  have surj := ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective p inj)
      (by rw [Fintype.card_fin]; exact d.support_card)⟩).2
  obtain ⟨j,e⟩ := surj ⟨i,h⟩
  exact ⟨j,congrArg Subtype.val e⟩

theorem E_zero (i : L) (j : Fin 4) (ne : i ≠ d.pick j) : d.E i j = 0 := by
  by_contra h
  have he := d.eigen_E i j h
  obtain ⟨k,rfl⟩ := d.support i (by rw [he]; exact value_ne _)
  exact ne (congrArg d.pick (value_injective ((d.pick_value k).symm.trans he)))

theorem E_fixed (i : L) : ∑ j, d.E i j * (weights j : ℂ) = (d.m i : ℂ) := by
  have f : d.S *ᵥ (fun i => (d.m i : ℂ)) = (fun i => (d.m i : ℂ)) := funext d.fixed
  have g : d.Sᴴ *ᵥ (fun i => (d.m i : ℂ)) = (fun i => (d.m i : ℂ)) := by
    rw [← f,Matrix.mulVec_mulVec,d.unitary,Matrix.one_mulVec]
    exact f.symm
  have a : d.R *ᵥ (W *ᵥ (fun i => (weights i : ℂ))) = (fun i => (d.m i : ℂ)) := by
    ext j
    simp [Matrix.mulVec,dotProduct,W_sum,R,m]
  change (d.E *ᵥ (fun i => (weights i : ℂ))) i = _
  rw [E,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,a,g]

theorem E_single (i : L) (j : Fin 4) :
    (d.R * W) i j = d.S i (d.pick j) * d.E (d.pick j) j := by
  rw [← d.S_E,Matrix.mul_apply,Finset.sum_eq_single (d.pick j)]
  · intro k _ ne
    rw [d.E_zero _ _ ne,mul_zero]
  simp

theorem E_one (j : Fin 4) : d.E (d.pick j) j = 1 := by
  have mult : d.E (d.pick j) j * weights j = (d.m (d.pick j) : ℂ) := by
    rw [← d.E_fixed,Finset.sum_eq_single j]
    · intro k _ ne
      rw [d.E_zero _ _ (fun h => ne (d.pick_injective h.symm)),zero_mul]
    simp
  have r := d.pick_value j
  have s : d.q (d.pick j) * d.E (d.pick j) j = W 0 j :=
    (d.E_single _ _).symm.trans (d.S_E ▸ d.unit_E j)
  have nq : d.q (d.pick j) ≠ 0 := left_ne_zero_of_mul (s ▸ W_ne j)
  have t := (div_eq_iff nq).mp r
  have square : (d.m (d.pick j) : ℂ)^2 = (weights j : ℂ)^2 := by
    calc
      _ = value j * d.q (d.pick j) * (d.E (d.pick j) j * (weights j : ℂ)) := by
        rw [mult,← t,sq]
      _ = _ := by rw [← mul_assoc,mul_assoc (value j),s,vacuum_value,sq]
  have ne : (d.m (d.pick j) : ℝ) = weights j := by
    have eq : (d.m (d.pick j) : ℝ)^2 = (weights j : ℝ)^2 := by exact_mod_cast square
    nlinarith [Nat.cast_nonneg (α := ℝ) (d.m (d.pick j)),Nat.cast_nonneg (α := ℝ) (weights j)]
  apply mul_right_cancel₀ (weights_ne j)
  rw [mult,one_mul]
  exact_mod_cast ne

theorem column (j : Fin 4) (i : L) : d.S i (d.pick j) = (d.R * W) i j := by
  rw [d.E_single,d.E_one,mul_one]

theorem q_pick (j : Fin 4) : d.q (d.pick j) = W 0 j := by
  rw [q,d.column,← d.S_E,d.unit_E]

theorem m_pick (j : Fin 4) : d.m (d.pick j) = weights j := by
  have h := d.pick_value j
  rw [eigen,d.q_pick,div_eq_iff (W_ne j),vacuum_value] at h
  exact_mod_cast h

end Data
end Palcoux
end CatLib.MoritaClassification
