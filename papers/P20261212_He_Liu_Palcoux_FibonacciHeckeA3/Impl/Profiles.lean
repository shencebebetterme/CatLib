/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GoldenModule
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Words

/-! # Simple dimensions in Proposition 10.1

All seven lists have the same second moments in the basis `1, φ`.
Their first moments already distinguish their based rings. The results
about categories below take the corresponding list of dimensions as input.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory
open scoped goldenRatio
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Rows of Table 1, indexed by the rank of the Hecke module. -/
inductive Row
  | r2 | r4 | r8 | r10 | r12 | r16 | r24
  deriving DecidableEq, Fintype, Repr

namespace Row

def moduleRank : Row → ℕ
  | .r2 => 2
  | .r4 => 4
  | .r8 => 8
  | .r10 => 10
  | .r12 => 12
  | .r16 => 16
  | .r24 => 24

def rank : Row → ℕ
  | .r2 => 7
  | .r4 => 8
  | .r8 => 8
  | .r10 => 7
  | .r12 => 12
  | .r16 => 12
  | .r24 => 24

/-- Constant coefficients of the simple dimensions. -/
def a : (r : Row) → Fin r.rank → ℕ
  | .r2 => ![1, 1, 1, 2, 2, 3, 8]
  | .r4 => ![1, 1, 3, 3, 4, 4, 4, 4]
  | .r8 => ![1, 0, 0, 1, 1, 1, 4, 8]
  | .r10 => ![1, 0, 2, 3, 3, 5, 6]
  | .r12 => ![1, 0, 0, 1, 1, 2, 3, 3, 3, 3, 4, 5]
  | .r16 => ![1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4]
  | .r24 => ![1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 5]

/-- Coefficients of `φ` in the same label order. -/
def b : (r : Row) → Fin r.rank → ℕ
  | .r2 => ![0, 3, 3, 3, 3, 6, 12]
  | .r4 => ![0, 0, 6, 6, 6, 6, 6, 6]
  | .r8 => ![0, 1, 1, 1, 1, 2, 8, 12]
  | .r10 => ![0, 2, 4, 4, 4, 8, 10]
  | .r12 => ![0, 1, 1, 1, 3, 3, 4, 4, 5, 5, 7, 8]
  | .r16 => ![0, 0, 2, 2, 4, 4, 4, 4, 6, 6, 6, 6]
  | .r24 => ![0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 8]

variable (r : Row)

def dim (i : Fin r.rank) : ℝ := r.a i + r.b i * φ

/-- For the Hecke category the entries are `φ ^ ℓ(w)`, in the reduced word
order used to compute the internal ends. -/
theorem hecke_dim (i : Fin 24) : r24.dim i = φ ^ (Actions.word i).length := by
  let coeff : ℕ → ℕ × ℕ := fun n => match n with
    | 0 => (1,0) | 1 => (0,1) | 2 => (1,1) | 3 => (1,2)
    | 4 => (2,3) | 5 => (3,5) | _ => (5,8)
  have h : ∀ j : Fin 24, (r24.a j, r24.b j) = coeff (Actions.word j).length ∧
      (Actions.word j).length ≤ 6 := by unfold coeff; decide +kernel
  obtain ⟨p, q⟩ := h i
  unfold dim
  rw [(Prod.mk.inj p).1, (Prod.mk.inj p).2]
  generalize (Actions.word i).length = n at *
  have recφ (m : ℕ) : φ ^ (m + 2) = φ ^ (m + 1) + φ ^ m :=
    by linarith [Real.goldenRatio_pow_sub_goldenRatio_pow m]
  have h3 : φ ^ 3 = φ ^ 2 + φ := by simpa only [pow_one] using recφ 1
  have h4 : φ ^ 4 = φ ^ 3 + φ ^ 2 := recφ 2
  have h5 : φ ^ 5 = φ ^ 4 + φ ^ 3 := recφ 3
  have h6 : φ ^ 6 = φ ^ 5 + φ ^ 4 := recφ 4
  interval_cases n <;> norm_num [coeff, h6, h5, h4, h3] <;> ring

/-- The two coefficient columns have the common Gram matrix from §7.1. -/
theorem moments : (∑ i, r.a i ^ 2) = 84 ∧ (∑ i, r.a i * r.b i) = 132 ∧
    (∑ i, r.b i ^ 2) = 216 := by
  cases r <;> decide +kernel

theorem weighted_sum : ∑ i, (r.a i : ℝ) * r.dim i = 84 + 132*φ := by
  obtain ⟨aa,ab,_⟩ := r.moments
  calc
    _ = ((∑ i, r.a i ^ 2 : ℕ) : ℝ) + (∑ i, r.a i * r.b i : ℕ) * φ := by
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold dim; ring
    _ = _ := by rw [aa, ab]; norm_num

theorem sum_squares : ∑ i, r.dim i ^ 2 = (1 + φ^2) * (84 + 132 * φ) := by
  obtain ⟨aa,ab,bb⟩ := r.moments
  calc
    _ = ((∑ i, r.a i ^ 2 : ℕ) : ℝ) + (∑ i, r.a i * r.b i : ℕ) * (2*φ) +
        (∑ i, r.b i ^ 2 : ℕ) * φ^2 := by
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold dim; ring
    _ = _ := by
      rw [aa, ab, bb]
      push_cast
      linear_combination -132 * φ * Real.goldenRatio_sq

/-- All seven rows have global dimension `540 + 240√5`. -/
theorem global_dimension : ∑ i, r.dim i ^ 2 = 540 + 240 * Real.sqrt 5 := by
  rw [sum_squares, Real.goldenRatio_sq]
  have h : 2 * φ = 1 + Real.sqrt 5 := by unfold Real.goldenRatio; ring
  linear_combination 132 * Real.goldenRatio_sq + 240 * h

/-- The seven sums of simple dimensions have distinct rational parts. -/
theorem sum_injective : Function.Injective (fun s : Row => ∑ i, s.dim i) := by
  have sum (s : Row) : ∑ i, s.dim i = ((∑ i, s.a i : ℕ) : ℝ) + (∑ i, s.b i : ℕ) * φ := by
    simp [dim, sum_add_distrib, sum_mul]
  intro s t eq
  change ∑ i, s.dim i = ∑ i, t.dim i at eq
  rw [sum, sum] at eq
  have inj : ∀ u v : Row, (∑ i, u.a i) = (∑ i, v.a i) → u = v := by decide +kernel
  exact inj s t (GoldenRatio.coeff_nat eq).1

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- A numbering exhibiting a row of Proposition 10.1 in a fusion category. -/
def Realizes (e : Fin r.rank ≃ SimpleClass C) : Prop :=
  ∀ i, fusionFPDim ℂ (e i).rep = r.dim i

variable {r s : Row} {e : Fin r.rank ≃ SimpleClass C} {f : Fin s.rank ≃ SimpleClass D}

/-- Theorem 1.1, separation by based rings. An arbitrary bijection on
simple classes preserving the fusion coefficients forces equal rows. -/
theorem eq_of_based_iso (he : r.Realizes e) (hf : s.Realizes f)
    (g : SimpleClass C ≃ SimpleClass D)
    (h : ∀ i j k : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep k.rep =
      fusionMultiplicity ℂ (g i).rep (g j).rep (g k).rep) : r = s := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let q := e.trans g
  have eq (i : Fin r.rank) : fusionFPDim ℂ (e i).rep = fusionFPDim ℂ (q i).rep := by
    rw [← categoryTable_fpDim ℂ e, ← categoryTable_fpDim ℂ q]
    exact FusionTable.fpDim_relabel (Equiv.refl _) (fun x y z => h (e x) (e y) (e z)) i
  apply sum_injective
  refine Fintype.sum_equiv (q.trans f.symm) _ _ fun i => ?_
  rw [← he, ← hf, eq]
  simp

end Row
end CatLib.MoritaClassification
