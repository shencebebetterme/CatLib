/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:42:17 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalDatum
public import Mathlib.GroupTheory.SemidirectProduct

/-! # Symplectic transvections over the field of two elements

Use multiplicative notation for vector addition and ±1 for the
values of the symplectic form, as in the character pairing.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]

structure BinarySymplectic (V : Type) [CommGroup V] where
  square (x : V) : x*x = 1
  form : V ≃* (V →* ℂˣ)
  diag (x : V) : form x x = 1

namespace BinarySymplectic
variable (p : BinarySymplectic V)
local notation "Sp" => p.symplectic

theorem signs (x y : V) : p.form x y = 1 ∨ p.form x y = -1 := by
  have e : (p.form x y : ℂ)^2 = 1 := by
    rw [sq,← Units.val_mul,← map_mul,p.square,map_one,Units.val_one]
  exact (sq_eq_one_iff.mp e).imp Units.ext Units.ext

theorem sym (x y : V) : p.form x y = p.form y x := by
  have e := p.diag (x*y)
  rw [map_mul p.form, MonoidHom.mul_apply, map_mul,map_mul,p.diag,p.diag,one_mul,mul_one] at e
  apply mul_left_cancel (a := p.form x y)
  rw [e, ← map_mul,p.square,map_one]

theorem partner {v : V} (n : v ≠ 1) : ∃ x, p.form v x ≠ 1 := by
  by_contra! h
  exact n (p.form.injective (MonoidHom.ext fun x => by rw [h,map_one]; rfl))

def symplectic : Subgroup (MulAut V) where
  carrier := {f | ∀ x y, p.form (f x) (f y) = p.form x y}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg x y := (hf (g x) (g y)).trans (hg x y)
  inv_mem' {f} hf x y := by
    change p.form (f.symm x) (f.symm y) = _
    rw [← hf (f.symm x) (f.symm y),MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

def shear (v x : V) := if p.form v x = 1 then x else x*v

omit p in
theorem minus_ne_one : (-1 : ℂˣ) ≠ 1 := fun e => (by norm_num : (-1 : ℂ) ≠ 1) (congrArg Units.val e)

theorem shear_mul (v x y : V) : p.shear v (x*y) = p.shear v x * p.shear v y := by
  rcases p.signs v x with hx|hx <;> rcases p.signs v y with hy|hy <;>
    simp [shear,hx,hy]
  · ac_rfl
  · ac_rfl
  · rw [mul_mul_mul_comm,p.square,mul_one]

theorem shear_square (v x : V) : p.shear v (p.shear v x) = x := by
  by_cases h : p.form v x = 1 <;> simp [shear,h,p.diag,mul_assoc,p.square]

theorem shear_form (v x y : V) :
    p.form (p.shear v x) (p.shear v y) = p.form x y := by
  have e : p.form x v = p.form v x := p.sym x v
  unfold shear
  split <;> split
  · rfl
  · rename_i h _
    rw [map_mul,e,h,mul_one]
  · rename_i _ h
    rw [map_mul p.form,MonoidHom.mul_apply,h,mul_one]
  · rename_i h k
    rw [map_mul p.form,MonoidHom.mul_apply,map_mul,map_mul,e,p.diag,(p.signs v x).resolve_left h,
      (p.signs v y).resolve_left k]
    simp

def transvection (v : V) : Sp :=
  ⟨⟨⟨p.shear v,p.shear v,p.shear_square v,p.shear_square v⟩,p.shear_mul v⟩,p.shear_form v⟩

theorem transvection_sq (v : V) : p.transvection v * p.transvection v = 1 := by
  apply Subtype.ext
  exact MulEquiv.ext (p.shear_square v)

theorem commute {v w : V} (h : p.form v w = 1) :
    p.transvection v * p.transvection w = p.transvection w * p.transvection v := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  change p.shear v (p.shear w x) = p.shear w (p.shear v x)
  by_cases a : p.form v x = 1 <;> by_cases b : p.form w x = 1 <;>
    simp [shear,h,(p.sym w v).trans h,a,b,mul_left_comm,mul_comm]

theorem separate {v w : V} (m : w ≠ 1) (ne : w ≠ v) :
    ∃ x, p.form v x = 1 ∧ p.form w x ≠ 1 := by
  by_contra! h
  obtain ⟨t,ht⟩ := p.partner m
  have e : p.form v t ≠ 1 := fun a => ht (h t a)
  apply ne
  apply p.form.injective
  apply MonoidHom.ext
  intro x
  by_cases a : p.form v x = 1
  · rw [h x a,a]
  · have b := h (x*t) (by rw [map_mul,(p.signs v x).resolve_left a,
      (p.signs v t).resolve_left e]; simp)
    rw [map_mul] at b
    have c : p.form w x ≠ 1 := by
      intro k
      rw [k,one_mul] at b
      exact ht b
    rw [(p.signs w x).resolve_left c,(p.signs v x).resolve_left a]

theorem perpendicular [Finite V] (big : 4 < Nat.card V) {v : V} (n : v ≠ 1) :
    ∃ w, w ≠ 1 ∧ w ≠ v ∧ p.form v w = 1 := by
  let := Fintype.ofFinite V
  obtain ⟨x,hx⟩ := p.partner n
  let s : Finset V := {1,v,x,v*x}
  have t : s.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card]
    have e : s.card ≤ 4 := by
      unfold s
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ
        ((Finset.card_insert_le ..).trans (Nat.succ_le_succ
          ((Finset.card_insert_le ..).trans (by simp)))))
    exact e.trans_lt big
  obtain ⟨y,_,hy⟩ := Finset.exists_mem_notMem_of_card_lt_card t
  simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at hy
  by_cases a : p.form v y = 1
  · exact ⟨y,hy.1,hy.2.1,a⟩
  refine ⟨y*x,fun e => hy.2.2.1 ?_,fun e => hy.2.2.2 ?_,?_⟩
  · rw [← one_mul x,← e,mul_assoc,p.square,mul_one]
  · rw [← e,mul_assoc,p.square,mul_one]
  · rw [map_mul,(p.signs v y).resolve_left a,(p.signs v x).resolve_left hx]
    simp

end BinarySymplectic
end CatLib
