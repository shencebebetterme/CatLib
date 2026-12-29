/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:08:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerWeights
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Integral weight bases at roots of unity

A grading retains the full integral label even when the torus eigenvalues
agree modulo periods. The support condition on divided-power matrices
implies integrability by finite dimensionality. The tensor basis carries
the sum grading by the divided-power coproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module CategoryTheory TensorProduct
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} {ι α β : Type*} [Field k] (D : Datum k ι)
local notation "C" => FiniteModuleRep k (Specialized D)

/-- A basis homogeneous for the integral weights. A nonzero entry of
`Eᵢ⁽ⁿ⁾` or `Fᵢ⁽ⁿ⁾` must shift the degree by `±nαᵢ`. -/
structure WeightBasis (X : C) (α : Type*) where
  basis : Basis α k X.V
  degree : α → ι → ℤ
  toral : ∀ a, HasWeight D X (degree a) (basis a)
  shift : ∀ s i n a b, basis.repr (X.ρ (dp D s i n) (basis a)) b ≠ 0 →
    degree b = degree a + displacement D s i n

namespace WeightBasis
variable {D} {X Y : FiniteModuleRep k (Specialized D)} (p : WeightBasis D X α)

/-- A module intertwiner respects integral weights if its nonzero entries
connect basis vectors of exactly the same degree. -/
def Preserves (q : WeightBasis D Y β) (f : X ⟶ Y) : Prop :=
  ∀ a b, q.basis.repr (f.hom.hom (p.basis a)) b ≠ 0 → q.degree b = p.degree a

/-- An upper bound on the absolute value of all coordinates at node `i`. -/
def bound [Fintype α] (i : ι) : ℕ := Finset.univ.sup (fun a => (p.degree a i).natAbs)

theorem le_bound [Fintype α] (a : α) (i : ι) : (p.degree a i).natAbs ≤ p.bound i :=
  Finset.le_sup (f := fun a => (p.degree a i).natAbs) (Finset.mem_univ a)

/-- Every divided power beyond the coordinate bound acts by zero. -/
theorem vanishing [Fintype α] (s : Half) (i : ι) (n : ℕ) (hn : p.bound i < n) :
    X.ρ (dp D s i n) = 0 := by
  apply p.basis.ext
  intro a
  apply p.basis.ext_elem
  intro b
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  by_contra h
  have e := congrFun (p.shift s i n a b h) i
  have ha := p.le_bound a i
  have hb := p.le_bound b i
  cases s <;> simp only [Pi.add_apply, displacement, D.diag] at e <;> omega

/-- Integrability follows from the existence of a homogeneous basis. -/
theorem integrable (p : WeightBasis D X α) (i : ι) :
    ∃ m : ℕ, ∀ n > m, ∀ s, X.ρ (dp D s i n) = 0 := by
  let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  exact ⟨p.bound i, fun n h s => p.vanishing s i n h⟩

theorem torus_coord [Fintype α] (i : ι) (v : X.V) (b : α) :
    p.basis.repr (X.ρ (specialize D (torus D i)) v) b =
      weight (D.param i) (p.degree b i) * p.basis.repr v b := by
  nth_rw 1 [← p.basis.sum_repr v]
  simp only [map_sum, map_smul, p.toral _ i, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  simp [mul_comm]

private theorem torus_pow_coord [Fintype α] (i : ι) (n : ℕ) (v : X.V) (b : α) :
    p.basis.repr (X.ρ (specialize D (torus D i) ^ n) v) b =
      weight (D.param i) (p.degree b i) ^ n * p.basis.repr v b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, p.torus_coord, ih, pow_succ', mul_assoc]

private theorem torusInv_coord [Fintype α] (i : ι) (n : ℕ) (v : X.V) (b : α)
    (h : p.basis.repr (X.ρ (specialize D (torusInv D i) ^ n) v) b ≠ 0) :
    p.basis.repr v b ≠ 0 := by
  have e : specialize D (torus D i) * specialize D (torusInv D i) = 1 :=
    (generator_relations D).inv_right i
  have en : specialize D (torus D i) ^ n * specialize D (torusInv D i) ^ n = 1 := by
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, ← mul_assoc, mul_assoc (specialize D (torus D i)) (_ ^ n), ih, mul_one, e]
  have c := p.torus_pow_coord i n (X.ρ (specialize D (torusInv D i) ^ n) v) b
  rw [← Module.End.mul_apply, ← map_mul, en, map_one, Module.End.one_apply] at c
  rw [c]
  exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) h

variable [CharZero k]

/-- The ground field has degree zero. -/
def unit (D : Datum k ι) : WeightBasis D (FiniteModuleRep.unit k (Specialized D)) PUnit.{u+1} where
  basis := Basis.singleton PUnit.{u+1} k
  degree _ := 0
  toral a i := by
    change specializedAugmentation D (specialize D (torus D i)) * _ =
      (weight (D.param i) 0 * _ : k)
    rw [counit_torus, weight_zero]
    rfl
  shift s i n a b h := by
    by_cases hn : n = 0
    · simp [hn, displacement, funext_iff]
    · change (Basis.singleton PUnit.{u+1} k).repr
        (specializedAugmentation D (dp D s i n) * (Basis.singleton PUnit.{u+1} k) a) b ≠ 0 at h
      simp [counit_dp, hn] at h

omit [CharZero k] in
private theorem displacement_add (s : Half) (i : ι) (l m : ℕ) :
    displacement D s i (l+m) = displacement D s i l + displacement D s i m := by
  ext j
  simp [displacement, add_mul]

/-- The tensor product basis carries the integral sum of the two gradings. -/
def tensor (p : WeightBasis D X α) (q : WeightBasis D Y β) :
    WeightBasis D (FiniteModuleRep.tensor X Y) (α × β) where
  basis := p.basis.tensorProduct q.basis
  degree a := p.degree a.1 + q.degree a.2
  toral := by
    rintro ⟨a,b⟩
    erw [Basis.tensorProduct_apply p.basis q.basis a b]
    exact tensor_hasWeight D (p.toral a) (q.toral b)
  shift := by
    let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
    let := q.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k Y.V)
    rintro s i n ⟨a,b⟩ ⟨c,d⟩ h
    erw [Basis.tensorProduct_apply p.basis q.basis a b, FiniteModuleRep.tensor_ρ_apply_tmul] at h
    change (p.basis.tensorProduct q.basis).repr
      (TensorProduct.map _ _ (specializedCoproduct D (dp D s i n))) (c,d) ≠ 0 at h
    change p.degree c + q.degree d = p.degree a + q.degree b + _
    cases s with
    | pos =>
      rw [coproduct_pos, map_sum, map_sum, Finsupp.finsetSum_apply] at h
      obtain ⟨⟨l,m⟩,hl,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [map_smul, TensorProduct.map_tmul, map_smul, Finsupp.smul_apply,
        Basis.tensorProduct_repr_tmul_apply, FiniteModuleRep.eval_apply,
        FiniteModuleRep.eval_apply, map_mul, Module.End.mul_apply, q.torus_pow_coord,
        smul_eq_mul, smul_eq_mul] at he
      have h' := right_ne_zero_of_mul he
      have hc := p.shift .pos i l a c (right_ne_zero_of_mul h')
      have hd := q.shift .pos i m b d (right_ne_zero_of_mul (left_ne_zero_of_mul h'))
      have eq : l + m = n := Finset.mem_antidiagonal.mp hl
      rw [hc,hd,← eq,displacement_add]
      abel
    | neg =>
      rw [coproduct_neg, map_sum, map_sum, Finsupp.finsetSum_apply] at h
      obtain ⟨⟨l,m⟩,hl,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [map_smul, TensorProduct.map_tmul, map_smul, Finsupp.smul_apply,
        Basis.tensorProduct_repr_tmul_apply, FiniteModuleRep.eval_apply,
        FiniteModuleRep.eval_apply, map_mul, Module.End.mul_apply, smul_eq_mul, smul_eq_mul] at he
      have h' := right_ne_zero_of_mul he
      have hc := p.shift .neg i l a c
        (p.torusInv_coord i m _ c (right_ne_zero_of_mul h'))
      have hd := q.shift .neg i m b d (left_ne_zero_of_mul h')
      have eq : l + m = n := Finset.mem_antidiagonal.mp hl
      rw [hc,hd,← eq,displacement_add]
      abel

end WeightBasis
end CatLib.QuantumGroup.Lusztig
