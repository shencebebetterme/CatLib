/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:08:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MomentError

/-! # Recovering the top two weights from point counts

For an alternating Frobenius trace only two circles are needed. Below
them the coefficients can be arbitrary, including cancellations. Lagrange
interpolation on the finite union of the two spectra separates either
circle using only positive moments.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open scoped Classical
open Polynomial

/-- The top two weights in compactly supported cohomology occur with
opposite signs. In dimension d the radii are q^d and q^(d-1/2). -/
structure WeightExpansion (high middle : ℝ) (a b : ℕ) where
  top : Fin a → ℂ
  next : Fin b → ℂ
  size : ℕ
  low : Fin size → ℂ
  coeff : Fin size → ℂ
  top_norm : ∀ i, ‖top i‖ = high
  next_norm : ∀ i, ‖next i‖ = middle
  low_norm : ∀ i, ‖low i‖ < middle

namespace WeightExpansion
variable {H M : ℝ} {a b c d : ℕ} (P : WeightExpansion H M a b) (Q : WeightExpansion H M c d)

def test : (ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (∑ i, f (P.top i)) - (∑ i, f (P.next i)) + ∑ i, P.coeff i * f (P.low i)
  map_add' f g := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]; ring
  map_smul' r f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sub,Finset.mul_sum]
    simp_rw [mul_left_comm _ r]

def moment (m : ℕ) := P.test fun z => z ^ m

private theorem polynomial (h : ∀ m : ℕ, 0 < m → P.moment m = Q.moment m)
    (p : ℂ[X]) : P.test (fun z => z * p.eval z) = Q.test (fun z => z * p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    have e : (fun z => z * eval z (p+q)) =
        (fun z => z * eval z p) + (fun z => z * eval z q) := by
      funext z; simp [mul_add]
    rw [e,map_add,map_add,ip,iq]
  | monomial m x =>
    have e : (fun z => z * eval z (monomial m x)) = x • (fun z => z ^ (m+1)) := by
      funext z
      simp only [eval_monomial,Pi.smul_apply,smul_eq_mul,pow_succ']
      ring
    rw [e,map_smul,map_smul,show P.test (fun z => z ^ (m+1)) = _ from h _ (Nat.succ_pos m)]
    rfl

def nodes : Set ℂ := Set.range P.top ∪ Set.range P.next ∪ Set.range P.low

private theorem finite : P.nodes.Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

private theorem test_eq {f g : ℂ → ℂ} (h : Set.EqOn f g P.nodes) : P.test f = P.test g := by
  have u (i) := h (show P.top i ∈ P.nodes from .inl (.inl ⟨i,rfl⟩))
  have v (i) := h (show P.next i ∈ P.nodes from .inl (.inr ⟨i,rfl⟩))
  have w (i) := h (show P.low i ∈ P.nodes from .inr ⟨i,rfl⟩)
  simp only [test,LinearMap.coe_mk,AddHom.coe_mk,u,v,w]

theorem test_eq_of_moments (h : ∀ m : ℕ, 0 < m → P.moment m = Q.moment m)
    (f : ℂ → ℂ) (hf : f 0 = 0) : P.test f = Q.test f := by
  let s := (P.finite.union Q.finite).toFinset
  let t (z : ℂ) := f z / z
  let p := Lagrange.interpolate s id t
  have eq : Set.EqOn (fun z => z * p.eval z) f (P.nodes ∪ Q.nodes) := by
    intro z hz
    have hm : z ∈ s := (P.finite.union Q.finite).mem_toFinset.mpr hz
    have e : p.eval z = t z := Lagrange.eval_interpolate_at_node t (Set.injOn_id _) hm
    dsimp only
    rw [e]
    by_cases he : z = 0
    · simp [he,hf]
    exact mul_div_cancel₀ _ he
  exact (P.test_eq (fun _ hx => eq (.inl hx))).symm.trans
    ((P.polynomial Q h p).trans (Q.test_eq (fun _ hx => eq (.inr hx))))

private def circle (r : ℝ) (z : ℂ) : ℂ := if ‖z‖ = r then 1 else 0

private theorem high (h : M < H) : P.test (circle H) = a := by
  have hl (i) := (P.low_norm i).trans h
  simp [test,circle,P.top_norm,P.next_norm,h.ne,fun i => (hl i).ne]

private theorem middle (h : M < H) : P.test (circle M) = -(b : ℂ) := by
  simp [test,circle,P.top_norm,P.next_norm,h.ne',fun i => (P.low_norm i).ne]

theorem dimensions (hm : 0 < M) (hh : M < H)
    (h : ∀ m : ℕ, 0 < m → P.moment m = Q.moment m) : a = c ∧ b = d := by
  have u := P.test_eq_of_moments Q h (circle H) (by simp [circle,(hm.trans hh).ne])
  have v := P.test_eq_of_moments Q h (circle M) (by simp [circle,hm.ne])
  rw [P.high hh,Q.high hh] at u
  rw [P.middle hh,Q.middle hh,neg_inj] at v
  exact ⟨Nat.cast_injective (R := ℂ) u,Nat.cast_injective (R := ℂ) v⟩

open Filter Topology in
/-- Two asymptotic moment formulas give the same multiplicities as
soon as the error is little-o of the smaller of the two main radii. -/
theorem dimensions_of_limit (hm : 0 < M) (hh : M < H)
    (h : Tendsto (fun m : ℕ => (P.moment m - Q.moment m) / (M : ℂ) ^ m) atTop (𝓝 0)) :
    a = c ∧ b = d := by
  let s := (P.finite.union Q.finite).toFinset
  have support : ∀ {f g : ℂ → ℂ}, Set.EqOn f g (s : Set ℂ) →
      (P.test - Q.test) f = (P.test - Q.test) g := by
    intro f g eq
    have e : Set.EqOn f g (P.nodes ∪ Q.nodes) := fun z hz =>
      eq ((P.finite.union Q.finite).mem_toFinset.mpr hz)
    rw [LinearMap.sub_apply,LinearMap.sub_apply,P.test_eq (fun _ hx => e (.inl hx)),
      Q.test_eq (fun _ hx => e (.inr hx))]
  have eq (r : ℝ) (hr : M ≤ r) : P.test (circle r) = Q.test (circle r) :=
    sub_eq_zero.mp (SpectralTest.cancel support hm h (circle r)
      (fun z hz => by simp [circle,(hz.trans_le hr).ne]))
  have u := eq H hh.le
  have v := eq M le_rfl
  rw [P.high hh,Q.high hh] at u
  rw [P.middle hh,Q.middle hh,neg_inj] at v
  exact ⟨Nat.cast_injective (R := ℂ) u,Nat.cast_injective (R := ℂ) v⟩

end WeightExpansion
end CatLib.Frobenius.External.Companion
