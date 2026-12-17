/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:22:40 +08:00
-/
module

public import CatLib.Models.RepS3.Category
public import CatLib.FusionRing.Table.Spectral
public import Mathlib.Algebra.Group.Fin.Basic

/-! # Cyclic permutation of copies of Rep(S₃), Example 11.2

Use zero-based positions, so the first copy is 0 and the last is −1.
Within each copy, labels 0, 1, 2 denote the unit, standard and sign.
We work on the simple basis of the crossed product. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

abbrev Color := Fin 3
abbrev Word (n : ℕ) := Fin n → Color
abbrev Label (n : ℕ) := Fin n × Word n

def localCoeff : FusionTable 3 := RankThree.selfDualTable 1 0 1 0

theorem repS3_coeff : categoryTable ℂ RepS3.numbering = localCoeff :=
  RepS3.category_table

theorem local_laws : localCoeff.Laws 0 id := by decide

theorem local_comm : ∀ a b c, localCoeff a b c = localCoeff b a c := by decide

theorem local_cases : ∀ a b c, localCoeff a b c = 0 ∨ localCoeff a b c = 1 := by decide

theorem standard_square : ∀ c, localCoeff 1 1 c = 1 := by decide

theorem local_degree : ∀ a b, RepS3.degree a * RepS3.degree b =
    ∑ c, localCoeff a b c * RepS3.degree c := by decide

variable {n : ℕ} [NeZero n]

def shift (g : Fin n) : Equiv.Perm (Word n) where
  toFun v i := v (i - g)
  invFun v i := v (i + g)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

theorem shift_add (g h : Fin n) (v : Word n) :
    shift (g+h) v = shift g (shift h v) := by
  funext i
  change v (i-(g+h)) = v (i-g-h)
  rw [sub_add_eq_sub_sub]

@[simp] theorem shift_zero (v : Word n) : shift 0 v = v := by
  funext i
  exact congrArg v (sub_zero _)

@[simp] theorem shift_unit (g : Fin n) : shift g 0 = 0 := rfl

omit [NeZero n] in
def product (u v w : Word n) := ∏ i, localCoeff (u i) (v i) (w i)

/-- Crossed multiplication on homogeneous simples. -/
def coeff (x y z : Label n) : ℕ :=
  if x.1 + y.1 = z.1 then product x.2 (shift x.1 y.2) z.2 else 0

def unit (n : ℕ) [NeZero n] : Label n := (0,0)

def dual (x : Label n) : Label n := (-x.1, shift (-x.1) x.2)

theorem dual_involutive (x : Label n) : dual (dual x) = x := by
  simp [dual,← shift_add]

omit [NeZero n] in
theorem product_shift (u v w : Word n) (g : Fin n) [NeZero n] :
    product (shift g u) (shift g v) (shift g w) = product u v w := by
  exact Equiv.prod_comp (Equiv.subRight g) (fun i => localCoeff (u i) (v i) (w i))

omit [NeZero n] in
theorem product_comm (u v w : Word n) : product u v w = product v u w :=
  Finset.prod_congr rfl fun _ _ => local_comm _ _ _

omit [NeZero n] in
theorem prod_pred {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    (∏ i, if P i then (1 : ℕ) else 0) = if ∀ i, P i then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

omit [NeZero n] in
theorem product_left (v w : Word n) : product 0 v w = if v = w then 1 else 0 := by
  simp only [product,Pi.zero_apply,local_laws.leftUnit]
  rw [prod_pred]
  congr 1
  exact propext funext_iff.symm

omit [NeZero n] in
theorem product_unit (v w : Word n) : product v w 0 = if v = w then 1 else 0 := by
  simp only [product,Pi.zero_apply,local_laws.coeff_unit,id_eq]
  rw [prod_pred]
  congr 1
  exact propext funext_iff.symm

theorem coeff_left (v w : Label n) : coeff (unit n) v w = if v = w then 1 else 0 := by
  simp only [coeff,unit,zero_add,shift_zero,product_left,← ite_and,Prod.ext_iff]

theorem coeff_right (v w : Label n) : coeff v (unit n) w = if v = w then 1 else 0 := by
  simp only [coeff,unit,add_zero,shift_unit,product_comm v.2,product_left,← ite_and,Prod.ext_iff]

theorem coeff_unit (v w : Label n) : coeff v w (unit n) = if dual v = w then 1 else 0 := by
  have eq : v.2 = shift v.1 w.2 ↔ shift (-v.1) v.2 = w.2 := by
    rw [← (shift (-v.1)).injective.eq_iff (a := v.2) (b := shift v.1 w.2),
      ← shift_add,neg_add_cancel,shift_zero]
  simp only [coeff,unit,dual,product_unit,eq,← ite_and,Prod.ext_iff,neg_eq_iff_add_eq_zero]

theorem dual_coeff (v w z : Label n) : coeff v w z = coeff (dual w) (dual v) (dual z) := by
  have e : -w.1 + -v.1 = -z.1 ↔ v.1 + w.1 = z.1 := by rw [← neg_add_rev, neg_inj]
  simp only [coeff,dual,e]
  split_ifs with h
  · rw [← h,← shift_add,neg_add_rev,product_comm v.2,← product_shift (shift _ _) v.2 z.2 (-w.1 + -v.1),
      ← shift_add,show -w.1 + -v.1 + v.1 = -w.1 by abel]
  · rfl

omit [NeZero n] in
theorem product_assoc (a b c d : Word n) :
    ∑ e, product a b e * product e c d = ∑ e, product b c e * product a e d := by
  simp only [product,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Color)
    (fun i e => localCoeff (a i) (b i) e * localCoeff e (c i) (d i)),
    ← Fintype.prod_sum (κ := fun _ : Fin n => Color)
    (fun i e => localCoeff (b i) (c i) e * localCoeff (a i) e (d i))]
  exact Finset.prod_congr rfl fun _ _ => local_laws.assoc _ _ _ _

theorem sum_coeff (x y : Label n) (f : Label n → ℕ) :
    ∑ z, coeff x y z * f z =
      ∑ v, product x.2 (shift x.1 y.2) v * f (x.1+y.1,v) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [coeff,ite_mul]

theorem coeff_assoc (x y z w : Label n) :
    ∑ a, coeff x y a * coeff a z w = ∑ a, coeff y z a * coeff x a w := by
  rw [sum_coeff x y (fun a => coeff a z w),sum_coeff y z (fun a => coeff x a w)]
  simp only [coeff,add_assoc]
  split_ifs
  · rw [shift_add,product_assoc,← Equiv.sum_comp (shift x.1)]
    exact Finset.sum_congr rfl fun v _ => by rw [product_shift]
  · simp

/-- The crossed product as a numbered CatLib fusion table. -/
def table {r : ℕ} (e : Fin r ≃ Label n) : FusionTable r := fun i j k => coeff (e i) (e j) (e k)

theorem laws {r : ℕ} (e : Fin r ≃ Label n) :
    (table e).Laws (e.symm (unit n)) (fun i => e.symm (dual (e i))) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j; simp [table,coeff_left]
  · intro i j; simp [table,coeff_right]
  · intro i; simp [dual_involutive]
  · intro i j; simp [table,coeff_unit,Equiv.symm_apply_eq]
  · intro i j k; simpa only [table,Equiv.apply_symm_apply] using dual_coeff (e i) (e j) (e k)
  · intro i j k l
    simpa only [table,← Equiv.sum_comp e] using coeff_assoc (e i) (e j) (e k) (e l)

end CatLib.Frobenius.CyclicExample
