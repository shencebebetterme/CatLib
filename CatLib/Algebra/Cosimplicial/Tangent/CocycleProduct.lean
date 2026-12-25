/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:55:04 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Leibniz


/-! # Products of cycles and boundaries

Either factor may have degree zero. In positive degree the second
primitive acquires the sign of the first factor.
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

theorem closed (x : Z E m) : d E m x.val = 0 := x.property

theorem cup_closed (e : m+n=k) (x : Z E m) (y : Z E n) :
    d E k (cup E e x.val y.val) = 0 := by
  rw [leibniz E e (by omega) (by omega), closed, closed, map_zero, LinearMap.zero_apply,
    map_zero, smul_zero, zero_add]

/-- Cup product restricted to cycles. -/
def cupZ (e : m+n=k) : Z E m →ₗ[R] Z E n →ₗ[R] Z E k where
  toFun x := ((cup E e x.val).comp (Z E n).subtype).codRestrict _ (fun y => cup_closed E e x y)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact DFunLike.congr_fun (map_add (cup E e) x.val y.val) z.val
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact DFunLike.congr_fun (map_smul (cup E e) r x.val) z.val

theorem cupZ_val (e : m+n=k) (x : Z E m) (y : Z E n) :
    (cupZ E e x y).val = cup E e x.val y.val := rfl

theorem cupZ_left (e : m+n=k) (x : Z E m) (y : Z E n) (h : cls E m x = 0) :
    cls E k (cupZ E e x y) = 0 := by
  cases m with
  | zero =>
    have p : x = 0 := Subtype.ext ((cls_zero E _).mp h)
    rw [p, map_zero, LinearMap.zero_apply, map_zero]
  | succ m =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨z,hz⟩ := (cls_succ E m _).mp h
      apply (cls_succ E k _).mpr
      have a : m+n=k := by omega
      refine ⟨cup E a z y.val, ?_⟩
      rw [leibniz E a e (by omega), hz, closed, map_zero, smul_zero, add_zero, cupZ_val]

theorem cupZ_right (e : m+n=k) (x : Z E m) (y : Z E n) (h : cls E n y = 0) :
    cls E k (cupZ E e x y) = 0 := by
  cases n with
  | zero =>
    have p : y = 0 := Subtype.ext ((cls_zero E _).mp h)
    rw [p, map_zero, map_zero]
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨z,hz⟩ := (cls_succ E n _).mp h
      apply (cls_succ E k _).mpr
      have a : m+n=k := by omega
      refine ⟨(-1 : ℤ)^m • cup E a x.val z, ?_⟩
      rw [map_zsmul, leibniz E a (by omega) e, hz, closed, map_zero, LinearMap.zero_apply,
        zero_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, cupZ_val]

end CatLib.Cosimplicial.Tangent
