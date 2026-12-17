/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MixedTwo.Search

/-! # A residue bound for the mixed action in Theorem 7.1

Set `F = N(X₆)`. Subtracting its projection onto the two columns of
multiplicities leaves a matrix whose squared row norms are precisely
15 times the diagonal defects. Their sum is 15. This proves the
hypotheses of the short Gram enumeration without a search through pairs
of 7-by-7 matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.MixedTwo
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 900000

variable {ι : Type*} [Fintype ι]

def a (p : ι → Point) (i : ι) : ℤ := (p i).1
def b (p : ι → Point) (i : ι) : ℤ := (p i).2

/-- Numerical inputs from two rank-two modules. The product identities
are the constant and golden-ratio coefficients of `dᵢdⱼ`.
The only exceptional products used are `Xₛ² = 1 + Xₛ + X₆` for
`s = 1,2` and the diagonal of `X₆²`. -/
structure Action (p : ι → Point) (M : Fin 7 → Matrix ι ι ℤ) : Prop where
  card : Fintype.card ι = 7
  pos : ∀ i, 0 < (p i).1 + (p i).2
  xx : ∑ i, (p i).1 ^ 2 = 84
  xy : ∑ i, (p i).1 * (p i).2 = 132
  yy : ∑ i, (p i).2 ^ 2 = 216
  unit : M 0 = 1
  nonneg : ∀ s i j, 0 ≤ M s i j
  constant : ∀ i j, a p i * a p j + b p i * b p j =
    M 0 i j + M 1 i j + M 2 i j + 2*M 3 i j + 2*M 4 i j + 3*M 5 i j + 8*M 6 i j
  linear : ∀ i j, a p i * b p j + b p i * a p j + b p i * b p j =
    3*M 1 i j + 3*M 2 i j + 3*M 3 i j + 3*M 4 i j + 6*M 5 i j + 12*M 6 i j
  symmetric : ∀ s, s = 1 ∨ s = 2 ∨ s = 6 → (M s)ᵀ = M s
  square : ∀ s, s = 1 ∨ s = 2 → M s * M s = 1 + M s + M 6
  eigenA : ∀ s, s = 1 ∨ s = 2 → M s *ᵥ a p = a p + (3 : ℤ) • b p
  eigenB : ∀ s, s = 1 ∨ s = 2 → M s *ᵥ b p = (3 : ℤ) • a p + (4 : ℤ) • b p
  square6 : ∀ i, (M 6 * M 6) i i = M 0 i i + 4*M 1 i i + 4*M 2 i i +
    5*M 3 i i + 5*M 4 i i + 9*M 5 i i + 19*M 6 i i
  trace6 : (M 6).trace = 27

namespace Action
variable {p : ι → Point} {M : Fin 7 → Matrix ι ι ℤ} (h : Action p M)
include h

theorem sixth_column (i : ι) :
    (∑ j, M 6 i j * a p j) = 8*a p i + 12*b p i ∧
    (∑ j, M 6 i j * b p j) = 12*a p i + 20*b p i := by
  have ha := congrArg (fun T => T *ᵥ a p) (h.square 1 (.inl rfl))
  have hb := congrArg (fun T => T *ᵥ b p) (h.square 1 (.inl rfl))
  simp only [add_mulVec, one_mulVec, ← mulVec_mulVec, h.eigenA 1 (.inl rfl),
    h.eigenB 1 (.inl rfl), mulVec_add, mulVec_smul] at ha hb
  have u := congrFun ha i
  have v := congrFun hb i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at u v
  change (M 6 *ᵥ a p) i = _ ∧ (M 6 *ᵥ b p) i = _
  constructor <;> linarith

theorem row_norm (i : ι) : (∑ j, M 6 i j ^ 2) =
    a p i ^ 2 + 2 * a p i * b p i + 2 * b p i ^ 2 - M 6 i i := by
  have norm : ∑ j, M 6 i j ^ 2 = (M 6 * M 6) i i := by
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [pow_two, show M 6 j i = M 6 i j from
      congrFun (congrFun (h.symmetric 6 (.inr (.inr rfl))) i) j]
  rw [norm]
  linear_combination h.square6 i - h.constant i i - h.linear i i

/-- The diagonal of the negative residual is nonnegative. -/
theorem defect_nonneg (i : ι) :
    15 * M 6 i i ≤ 3 * a p i ^ 2 + 2 * b p i ^ 2 - 2 * a p i * b p i := by
  let u := 3 * a p i - b p i
  let v := 2 * b p i - a p i
  have nn : 0 ≤ ∑ j, (15*M 6 i j - u*a p j - v*b p j)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have sq (j) : (15*M 6 i j - u*a p j - v*b p j)^2 =
      225 * M 6 i j ^ 2 + u^2 * a p j ^ 2 + v^2 * b p j ^ 2 -
      30*u * (M 6 i j * a p j) - 30*v * (M 6 i j * b p j) +
      2*u*v * (a p j * b p j) := by ring
  have xx : ∑ j, a p j ^ 2 = 84 := by unfold a; exact_mod_cast h.xx
  have xy : ∑ j, a p j * b p j = 132 := by unfold a b; exact_mod_cast h.xy
  have yy : ∑ j, b p j ^ 2 = 216 := by unfold b; exact_mod_cast h.yy
  simp only [sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, xx, xy, yy,
    (h.sixth_column i).1, (h.sixth_column i).2, h.row_norm] at nn
  unfold u v at nn
  linarith

omit h [Fintype ι] in
private theorem residue_cast (i : ι) :
    (residue (p i) : ℤ) = (3 * a p i ^ 2 + 2 * b p i ^ 2 - 2 * a p i * b p i) % 15 := by
  have hle : 2 * (p i).1 * (p i).2 ≤ 3 * (p i).1 ^ 2 + 2 * (p i).2 ^ 2 := by
    nlinarith [sq_nonneg ((p i).1 : ℤ), sq_nonneg ((p i).2 : ℤ),
      sq_nonneg (((p i).1 : ℤ) - (p i).2)]
  unfold residue a b
  rw [Int.natCast_emod, Int.ofNat_sub hle]
  push_cast
  ring

theorem residue_bound (i : ι) :
    residue (p i) % 3 = 0 ∧ (residue (p i) : ℤ) ≤
      3 * a p i ^ 2 + 2 * b p i ^ 2 - 2 * a p i * b p i - 15 * M 6 i i := by
  have hle := h.defect_nonneg i
  have hr := residue_cast (p := p) i
  have h3 : 3 * a p i ^ 2 + 2 * b p i ^ 2 - 2 * a p i * b p i =
      3 * (a p i ^ 2 + b p i ^ 2 - (M 1 i i + M 2 i i + M 3 i i + M 4 i i +
        2*M 5 i i + 4*M 6 i i)) := by
    linear_combination -(h.linear i i)
  omega

theorem budget : ∑ i, residue (p i) ≤ 15 := by
  have c := sum_le_sum (s := univ) fun i _ => (h.residue_bound i).2
  have xx : ∑ j, a p j ^ 2 = 84 := by unfold a; exact_mod_cast h.xx
  have xy : ∑ j, a p j * b p j = 132 := by unfold a b; exact_mod_cast h.xy
  have yy : ∑ j, b p j ^ 2 = 216 := by unfold b; exact_mod_cast h.yy
  have tr : ∑ i, M 6 i i = 27 := h.trace6
  simp only [sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum, xx, xy, yy, tr] at c
  rw [← Int.ofNat_le]
  rw [Nat.cast_sum]
  exact c.trans (by norm_num)

theorem dichotomy :
    ∃ L, (L = regular ∨ L = odd) ∧ ∀ d, L.count d = (univ.filter fun i => p i = d).card :=
  profiles p h.card h.pos h.xx h.xy h.yy (fun i => (h.residue_bound i).1) h.budget

/-- Entries of the smallest diagonal in the two cases. -/
private theorem diagonal {i : ι} (small : p i = (1,1)) :
    M 1 i i + M 2 i i = 1 ∧ M 3 i i = 0 ∧ M 4 i i = 0 ∧ M 5 i i = 0 ∧ M 6 i i = 0 := by
  have c := h.constant i i
  have d := h.linear i i
  norm_num [a, b, small, h.unit, Matrix.one_apply] at c d
  have nn (s) := h.nonneg s i i
  have n1 := nn 1
  have n2 := nn 2
  have n3 := nn 3
  have n4 := nn 4
  have n5 := nn 5
  have n6 := nn 6
  omega

private theorem between {i j : ι} (ne : i ≠ j) (hi : p i = (1,1)) (hj : p j = (1,1)) :
    M 1 i j = 0 ∧ M 2 i j = 0 ∧ M 6 i j = 0 := by
  have c := h.constant i j
  have d := h.linear i j
  norm_num [a, b, hi, hj, h.unit, Matrix.one_apply, ne] at c d
  have nn (s) := h.nonneg s i j
  have n1 := nn 1
  have n2 := nn 2
  have n3 := nn 3
  have n4 := nn 4
  have n5 := nn 5
  have n6 := nn 6
  omega

theorem row_product (s : Fin 7) (hs : s = 1 ∨ s = 2) (i j : ι) :
    ∑ k, M s i k * M s j k = (if i = j then 1 else 0) + M s i j + M 6 i j := by
  change (M s * (M s)ᵀ) i j = _
  have sym : (M s)ᵀ = M s := h.symmetric _ (by tauto)
  rw [sym, h.square _ hs]
  simp [Matrix.one_apply]

/-- A loop at a minimum has just one further neighbor, necessarily
of type `(3,6)` by the eigenvector equations. -/
theorem neighbor {i : ι} (hi : p i = (1,1)) {s : Fin 7} (hs : s = 1 ∨ s = 2)
    (loop : M s i i = 1) : ∃ k, p k = (3,6) ∧ M s i k = 1 := by
  have r := h.row_product s hs i i
  rw [ite_eq_left rfl, loop, (h.diagonal hi).2.2.2.2] at r
  have rem : ∑ j ∈ univ.erase i, M s i j * M s i j = 1 := by
    have e := sum_erase_add _ (fun j => M s i j * M s i j) (mem_univ i)
    rw [r, loop] at e
    omega
  obtain ⟨k, hk, nz⟩ := exists_ne_zero_of_sum_ne_zero (rem.trans_ne one_ne_zero)
  have km : M s i k = 1 := by
    have le := single_le_sum (f := fun j => M s i j * M s i j)
      (fun j _ => mul_self_nonneg _) hk
    rw [rem] at le
    have nz' : M s i k ≠ 0 := fun z => nz (by rw [z, mul_zero])
    have lo := h.nonneg s i k
    have : 1 ≤ M s i k := by omega
    nlinarith
  have rest : ∑ j ∈ (univ.erase i).erase k, M s i j * M s i j = 0 := by
    have e := sum_erase_add _ (fun j => M s i j * M s i j) hk
    rw [rem, km] at e
    omega
  have ev (x : ι → ℤ) : (M s *ᵥ x) i = x i + x k := by
    change ∑ j, M s i j * x j = _
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hk, km, loop]
    have v : ∑ j ∈ (univ.erase i).erase k, M s i j * x j = 0 := by
      apply sum_eq_zero
      intro j hj
      have le := single_le_sum (f := fun j => M s i j * M s i j)
        (fun _ _ => mul_self_nonneg _) hj
      rw [rest] at le
      have z : M s i j = 0 := by nlinarith
      rw [z, zero_mul]
    rw [v]
    ring
  have ca := ev (a p)
  have cb := ev (b p)
  rw [h.eigenA _ hs] at ca
  rw [h.eigenB _ hs] at cb
  norm_num [a, b, hi] at ca cb
  exact ⟨k, Prod.ext (by simp; omega) (by simp; omega), km⟩

private theorem distinct_loops {i j : ι} (ne : i ≠ j) (hi : p i = (1,1)) (hj : p j = (1,1))
    (uniq : ∀ k l, p k = (3,6) → p l = (3,6) → k = l)
    {s : Fin 7} (hs : s = 1 ∨ s = 2) (li : M s i i = 1) (lj : M s j j = 1) : False := by
  obtain ⟨k, hk, ik⟩ := h.neighbor hi hs li
  obtain ⟨l, hl, jl⟩ := h.neighbor hj hs lj
  obtain rfl := uniq k l hk hl
  obtain ⟨a₁, a₂, f⟩ := h.between ne hi hj
  have z : M s i j = 0 := by rcases hs with rfl | rfl <;> assumption
  have le := single_le_sum (f := fun r => M s i r * M s j r)
    (fun r _ => mul_nonneg (h.nonneg s i r) (h.nonneg s j r)) (mem_univ k)
  rw [ik, jl, h.row_product _ hs, ite_eq_right ne, z, f] at le
  norm_num at le

/-- The dimension-one column gives the regular branch. In the odd
branch the two minima have opposite loops, one over each of `X₁,X₂`.
This recovers the internal-end columns without enumerating matrices. -/
theorem minima :
    (∃ i, p i = (1,0)) ∨
    ∃ i j, i ≠ j ∧ p i = (1,1) ∧ p j = (1,1) ∧
      (∀ s, M s i i = (if s = 0 then 1 else 0) + (if s = 1 then 1 else 0)) ∧
      (∀ s, M s j j = (if s = 0 then 1 else 0) + (if s = 2 then 1 else 0)) := by
  obtain ⟨L, rfl | rfl, count⟩ := h.dichotomy
  · left
    have c := (count (1,0)).symm
    change _ = 1 at c
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (c.trans_gt zero_lt_one)
    exact ⟨i, (mem_filter.mp hi).2⟩
  right
  have two := (count (1,1)).symm
  change _ = 2 at two
  have one := (count (3,6)).symm
  change _ = 1 at one
  obtain ⟨i, j, ne, both⟩ := Finset.card_eq_two.mp two
  have h0 (k) : k ∈ ({i,j} : Finset ι) ↔ p k = (1,1) := by rw [← both]; simp
  have hi : p i = (1,1) := (h0 i).mp (by simp)
  have hj : p j = (1,1) := (h0 j).mp (by simp)
  have uniq (k l) (hk : p k = (3,6)) (hl : p l = (3,6)) : k = l := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp one
    have a : k ∈ ({q} : Finset ι) := hq ▸ mem_filter.mpr ⟨mem_univ _, hk⟩
    have b : l ∈ ({q} : Finset ι) := hq ▸ mem_filter.mpr ⟨mem_univ _, hl⟩
    exact (mem_singleton.mp a).trans (mem_singleton.mp b).symm
  have loop {k : ι} (hk : p k = (1,1)) :
      (M 1 k k = 1 ∧ M 2 k k = 0) ∨ (M 2 k k = 1 ∧ M 1 k k = 0) := by
    have sum := (h.diagonal hk).1
    have a := h.nonneg 1 k k
    have b := h.nonneg 2 k k
    omega
  have fill {k : ι} (hk : p k = (1,1)) (s : Fin 7)
      (x : M 1 k k = if s = 1 then 1 else 0) (y : M 2 k k = if s = 2 then 1 else 0)
      (hs : s = 1 ∨ s = 2) (t : Fin 7) :
      M t k k = (if t = 0 then 1 else 0) + (if t = s then 1 else 0) := by
    obtain ⟨_, c, d, e, f⟩ := h.diagonal hk
    rcases hs with rfl | rfl <;> fin_cases t <;> simp [h.unit, x, y, c, d, e, f]
  rcases loop hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases loop hj with ⟨c, d⟩ | ⟨c, d⟩
  · exact (h.distinct_loops ne hi hj uniq (Or.inl rfl) a c).elim
  · exact ⟨i, j, ne, hi, hj, fill hi 1 a b (Or.inl rfl), fill hj 2 d c (Or.inr rfl)⟩
  · exact ⟨j, i, ne.symm, hj, hi, fill hj 1 c d (Or.inl rfl), fill hi 2 b a (Or.inr rfl)⟩
  · exact (h.distinct_loops ne hi hj uniq (Or.inr rfl) a c).elim

end Action
end CatLib.MoritaClassification.MixedTwo
