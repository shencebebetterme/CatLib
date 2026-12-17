/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX6
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.AlgebraX6.Columns

/-! # The four contractions of the transported matrices

The two matrices have 19 rows, indexed by output paths, and 525 columns,
indexed by the input paths. The four products are checked in the integral
basis, then evaluated at the positive golden ratio and the imaginary unit.
-/

@[expose] public section
namespace CatLib.MoritaClassification.AlgebraX6.Columns
open AlgebraX5 (Quad)

def digit (x : ℕ) (i : Fin 19) : ℤ :=
  ((x >>> (width * i.val) % (2 ^ width) : ℕ) : ℤ) - (2 : ℤ) ^ (width - 1)

def Packed.entry (p : Packed) (i : Fin 19) : Quad :=
  ⟨digit p.a i, digit p.b i, digit p.c i, digit p.d i⟩

def column (j : Fin 525) : Column :=
  chunks ⟨j.val / 25, by omega⟩ ⟨j.val % 25, by omega⟩

def total : (n : ℕ) → (Fin n → Quad) → Quad
  | 0, _ => Quad.scalar 0
  | n+1, f => (f 0).add (total n fun i => f i.succ)

def dot (r : Pair → Quad) (p : Packed) :=
  total 19 fun i => (r (root i)).mul (p.entry i)

def scaled (x : Quad) : Quad := x.mul (Quad.scalar factor)

def Agrees (p : Column) (r : Contract) : Prop :=
  dot Pair.b p.B = scaled r.bB ∧ dot Pair.a p.H = scaled r.aH ∧
  dot Pair.a p.B = scaled r.aB ∧ dot Pair.b p.H = scaled r.bH

instance (p : Column) (r : Contract) : Decidable (Agrees p r) := by
  unfold Agrees
  infer_instance

set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

private theorem all : ∀ i j, Agrees (chunks i j) (AlgebraX6.chunks i j) := by
  intro i
  fin_cases i <;> decide +kernel

theorem agrees (j : Fin 525) : Agrees (column j) (remote j) :=
  all ⟨j.val / 25, by omega⟩ ⟨j.val % 25, by omega⟩

theorem val_total (n : ℕ) (f : Fin n → Quad) : (total n f).val = ∑ i, (f i).val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Quad.val_add, ih, Fin.sum_univ_succ]

noncomputable def Packed.coeff (p : Packed) (i : Fin 19) : ℂ :=
  (p.entry i).val / ((den : ℂ) * factor)

theorem product (r : Pair → Quad) (p : Packed) (q : Quad) (h : dot r p = scaled q) :
    (∑ i : Fin 19, (r (root i)).val / (den : ℂ) * p.coeff i) = q.val / (den : ℂ)^2 := by
  have eq := congrArg Quad.val h
  simp only [dot, scaled, val_total, Quad.val_mul, Quad.val_scalar] at eq
  simp only [Packed.coeff, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, eq]
  have hd : (den : ℂ) ≠ 0 := by norm_num [den]
  have hf : (factor : ℂ) ≠ 0 := by norm_num [factor]
  field_simp

/-- Contractions by the two root rows of Table 2 against each of the
two transported matrices. -/
theorem contractions (j : Fin 525) :
    let b := fun i => (root i).b.val / den
    let a := fun i => (root i).a.val / den
    let r := remote j
    let m := column j
    (∑ i, b i * m.B.coeff i) = r.bB.val / (den : ℂ)^2 ∧
    (∑ i, a i * m.H.coeff i) = r.aH.val / (den : ℂ)^2 ∧
    (∑ i, a i * m.B.coeff i) = r.aB.val / (den : ℂ)^2 ∧
    (∑ i, b i * m.H.coeff i) = r.bH.val / (den : ℂ)^2 := by
  obtain ⟨bb,ah,ab,bh⟩ := agrees j
  exact ⟨product _ _ _ bb, product _ _ _ ah, product _ _ _ ab, product _ _ _ bh⟩

end CatLib.MoritaClassification.AlgebraX6.Columns
