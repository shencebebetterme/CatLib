/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:01:50 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Descent

/-! # Removing a cubic scalar from conjugation of a modular translation -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup CongruenceProjection
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

open MulAut

variable {B H : Type*} [Group B] [Group H] {N : ℕ} [NeZero N]

theorem translation_derived {s t g : B} (s4 : s^4 = 1) (st : (s*t)^3 = s^2)
    {n : ℕ} (hn : ∃ k : ℕ, n = 1+12*k) :
    conj g t * (t^n)⁻¹ ∈ _root_.commutator B := by
  let f : B →* Abelianization B := Abelianization.of
  have e := congrArg f st
  rw [map_pow,map_mul,map_pow,mul_pow] at e
  have a : f t ^ 3 = (f s)⁻¹ := by
    apply mul_left_cancel (a := f s ^ 3)
    rw [e,show f s ^ 3 = f s ^ 2 * f s from pow_succ _ _,mul_assoc,mul_inv_cancel,mul_one]
  have b : f t ^ 12 = 1 := by
    rw [show 12 = 3*4 by rfl,pow_mul,a,inv_pow,← map_pow,s4,map_one,inv_one]
  obtain ⟨k,rfl⟩ := hn
  rw [← Abelianization.ker_of,MonoidHom.mem_ker]
  change f _ = 1
  rw [conj_apply,map_mul,map_mul,map_mul,map_inv,map_inv,map_pow,pow_add,pow_one,
    pow_mul,b,one_pow,mul_one]
  rw [mul_comm (f g),mul_assoc (f t),mul_inv_cancel,mul_one,mul_inv_cancel]

omit [NeZero N] in
theorem diagonal_conj (u : (ZMod N)ˣ) (n : ℕ) (hn : (n : ZMod N) = (u : ZMod N)^2) :
    conj (diagonal u) (upper 1) = upper (1 : ZMod N) ^ n := by
  rw [upper_pow,one_mul,hn,conj_apply,mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, diagonal, upper]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,sq,mul_assoc]

theorem exact_conjugation (p : B →* H) (sur : Function.Surjective p)
    (cent : ∀ z, p z = 1 → z ∈ center B) (root : Rooted p)
    (ρ : SL(2,ZMod N) →* H) {s t g : B} (s4 : s^4 = 1) (st : (s*t)^3 = s^2)
    (hs : ρ (inversion (ZMod N)) = p s) (ht : ρ (upper 1) = p t)
    {u : (ZMod N)ˣ} (hg : ρ (diagonal u) = p g)
    {n : ℕ} (hn : ∃ k : ℕ, n = 1+12*k) (hu : (n : ZMod N) = (u : ZMod N)^2)
    (cub : (conj g t * (t^n)⁻¹)^3 = 1) : conj g t = t^n := by
  let E := (ρ.comp (MonoidHom.fst _ B)).eqLocus (p.comp (MonoidHom.snd _ _))
  let f := (MonoidHom.fst _ B).comp E.subtype
  let q := (MonoidHom.snd _ B).comp E.subtype
  have sf : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := sur (ρ x)
    exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
  have ext (x y : E) (a : f x = f y) (b : q x = q y) : x = y :=
    Subtype.ext (Prod.ext a b)
  have ker (x : E) (hx : f x = 1) : p (q x) = 1 :=
    (show ρ (f x) = p (q x) from x.2).symm.trans (by rw [hx,map_one])
  have cf (x : E) (hx : f x = 1) : x ∈ center E :=
    mem_center_iff.mpr fun y => ext _ _ (by rw [map_mul,map_mul,hx,mul_one,one_mul])
      (by rw [map_mul,map_mul]; exact mem_center_iff.mp (cent _ (ker _ hx)) _)
  have rf : Rooted f := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := root _ (ker _ hx)
    let w : E := ⟨(1,y), (map_one ρ).trans hy.symm⟩
    refine ⟨w,rfl,ext _ _ ?_ ?_⟩
    · rw [map_pow,show f w = 1 from rfl,one_pow,hx]
    · rw [map_pow]; exact ey
  let S : E := ⟨(inversion _,s),hs⟩
  let T : E := ⟨(upper 1,t),ht⟩
  let G : E := ⟨(diagonal u,g),hg⟩
  have h4 : S^4 = 1 := ext _ _ (by rw [map_pow,map_one]; exact inversion_four _)
    (by rw [map_pow,map_one]; exact s4)
  have h3 : (S*T)^3 = S^2 := ext _ _ (by
    rw [map_pow,map_mul,map_pow]; exact (inversion_relation _).symm)
    (by rw [map_pow,map_mul,map_pow]; exact st)
  let z := conj G T * (T^n)⁻¹
  have hz : f z = 1 := by
    simp only [z,map_mul,map_inv,map_pow]
    exact mul_inv_eq_one.mpr (diagonal_conj u n hu)
  have eq : q z = conj g t * (t^n)⁻¹ := by
    simp only [z,conj_apply,map_mul,map_inv,map_pow]
    rfl
  have key := CubicMultiplier.trivial f sf cf rf z (translation_derived h4 h3 hn) hz
    (ext _ _ (by rw [map_pow,hz,one_pow,map_one]) (by rw [map_pow,eq,cub,map_one]))
  exact mul_inv_eq_one.mp (eq.symm.trans (by rw [key,map_one]))

end CatLib.CubicMultiplier
