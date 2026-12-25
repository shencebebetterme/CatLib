/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:54:23 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Cup
public import Mathlib.Tactic.Abel


/-! # Cancellation at the common vertex

Split the alternating sum at the common vertex. The two additional
terms on the product-rule side have equal values and opposite signs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (E : CosimplicialObject (AlgCat.{u} R)) {m n k a b c : ℕ}

theorem split_sum {G : Type*} [AddCommMonoid G] (e : m+n=k) (f : Fin (k+2) → G) :
    ∑ i, f i = (∑ i, f (early e i)) + ∑ j, f (late e j) := by
  let h : (m+1)+(n+1)=k+2 := by omega
  let g := f ∘ Fin.cast h
  have p : ∑ i, g i = ∑ i, f i := Fintype.sum_equiv (finCongr h) _ _ fun _ => rfl
  rw [← p, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext ?_)
    change m+1+i.val = m+i.succ.val
    rw [Fin.val_succ]; omega

/-- Davydov, §5. The Leibniz rule, including degree-zero factors. -/
theorem leibniz (e : m+n=k) (l : (m+1)+n=k+1) (r : m+(n+1)=k+1)
    (x : E.obj ⦋m⦌) (y : E.obj ⦋n⦌) :
    d E k (cup E e x y) =
      cup E l (d E m x) y + (-1 : ℤ)^m • cup E r x (d E n y) := by
  rw [d_apply, split_sum e, d_apply, d_apply, Fin.sum_univ_castSucc (n := m+1)
    (f := fun i => (-1 : ℤ)^i.val • E.δ i x), Fin.sum_univ_succ (n := n+1)
    (f := fun i => (-1 : ℤ)^i.val • E.δ i y)]
  simp only [map_add, map_sum, map_zsmul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Fin.val_last, Fin.val_zero, pow_zero, one_smul,
    smul_add, Finset.smul_sum, cup_meet E l r, cup_early E e l, cup_late E e r]
  have h (i : Fin (n+1)) : (-1 : ℤ)^(late e i).val =
      (-1 : ℤ)^m * (-1 : ℤ)^i.succ.val := pow_add _ _ _
  simp only [h, smul_smul, show (-1 : ℤ)^(m+1) = -((-1 : ℤ)^m) by rw [pow_succ, mul_neg_one],
    neg_smul]
  simp only [early, Fin.val_castSucc]
  abel

end CatLib.Cosimplicial.Tangent
