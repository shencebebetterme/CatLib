/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:08:43 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Layer
public import CatLib.NumberTheory.SmallHouse.SmallModulus

/-! # Full rotation orbits over a ramified base -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

structure Rotation (m q : ℕ) (x : ℂ) where
  pos : 0 < m
  qp : 0 < q
  r : ℂ
  prim : IsPrimitiveRoot r q
  b : Fin q → ℂ
  mem : ∀ i, b i ∈ R (m*q)
  lower : ∀ (i : Fin q) d, q ∣ i.val*d → b i ∈ R (m*d)
  sum : x = ∑ i, b i
  move : ∀ k : ℕ, ∃ σ : Aut, (∀ z ∈ R m, σ z = z) ∧ ∀ i, σ (b i) = (r^k)^i.val * b i

variable {m q : ℕ} {x : ℂ}

theorem rotation (hm : 0 < m) (hq : 0 < q) (cop : ∀ k : ℕ, q.Coprime (1+m*k))
    (hx : x ∈ R (m*q)) : Nonempty (Rotation m q x) := by
  have pos := Nat.mul_pos hm hq
  obtain ⟨w,hw⟩ := Sample.primitive pos.ne'
  have hr : IsPrimitiveRoot (w^m) q := hw.pow pos rfl
  obtain ⟨a,ha,e⟩ := expand hm hq hr hx
  refine ⟨hm,hq,w^m,hr,fun i => w^i.val*a i,fun i =>
    mul_mem (pow_mem (root_mem hw.pow_eq_one) _) (ring_mono (dvd_mul_right _ _) (ha i)),?_,e,?_⟩
  · intro i d hd
    apply mul_mem _ (ring_mono (dvd_mul_right _ _) (ha i))
    apply root_mem
    obtain ⟨j,hj⟩ := hd
    rw [← pow_mul,show i.val*(m*d) = m*q*j by
      rw [show i.val*(m*d) = m*(i.val*d) by ring,hj]; ring,pow_mul,hw.pow_eq_one,one_pow]
  · intro k
    obtain ⟨σ,h,fix⟩ := power_map hm hq hw.pow_eq_one (cop k) (by simp [Nat.ModEq])
    refine ⟨σ,fix,fun i => ?_⟩
    rw [map_mul,map_pow,fix _ (ha i),h,pow_add,pow_one,pow_mul,mul_comm w,mul_pow,mul_assoc]

namespace Rotation
variable (T : Rotation m q x)

include T

theorem top : 0 < m*q := Nat.mul_pos T.pos T.qp

theorem xm : x ∈ R (m*q) := by
  rw [T.sum]
  exact sum_mem fun i _ => T.mem i

theorem translate (k : ℕ) : ∃ σ : Aut, σ x = eval (T.r^k) T.b := by
  obtain ⟨σ,_,h⟩ := T.move k
  refine ⟨σ,(congrArg σ T.sum).trans ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun i _ => h i

theorem bound (small : Small x) (σ : Aut) (k : ℕ) : ‖σ (eval (T.r^k) T.b)‖ ≤ 76/33 := by
  obtain ⟨τ,h⟩ := T.translate k
  rw [← h]
  exact small.bound (τ.trans σ)

theorem mass (A : Sample (m*q)) : A.mass x = ∑ i, A.mass (T.b i) := by
  have eq := A.parseval_mass T.qp T.prim T.b
  have same (k : Fin q) : A.mass (eval (T.r^k.val) T.b) = A.mass x := by
    obtain ⟨σ,h⟩ := T.translate k.val
    rw [← h,A.mass_perm σ T.xm]
  simp only [same,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr T.qp.ne') eq

theorem coeff (small : Small x) {i j : Fin q} (e : conj (T.r ^ i.val) = T.r ^ j.val) :
    conj (T.b i) = T.b j := by
  let u (l : Fin q) := T.r ^ l.val
  have root (l) : u l ^q = 1 := by unfold u; rw [pow_right_comm,T.prim.pow_eq_one,one_pow]
  have inj : Function.Injective u := fun i j h => Fin.ext (T.prim.pow_inj i.isLt j.isLt h)
  have real (k : ℕ) : conj (wave univ u T.b k) = wave univ u T.b k := by
    obtain ⟨σ,h⟩ := T.translate k
    have f : wave univ u T.b k = eval (T.r^k) T.b :=
      sum_congr rfl fun i _ => by unfold u; rw [pow_right_comm]
    rw [f,← h,conj_comm T.top T.xm,small.real]
  have ext (v : Fin q → ℂ) (b : Fin q → ℂ) (r : ∀ l, v l ^ q = 1) :=
    extract (s := univ) (b := b) T.qp r (root j)
  have eq : coeffAt univ (conj ∘ u) (conj ∘ T.b) (u j) = coeffAt univ u T.b (u j) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr T.qp.ne' : (q:ℂ) ≠ 0)
    rw [← ext _ _ (fun l => by simp only [Function.comp_apply,← map_pow,root,map_one]),← ext _ _ root]
    refine sum_congr rfl fun k _ => ?_
    have h := real k
    simp only [wave,map_sum,map_mul,map_pow] at h
    exact congrArg (· / u j ^ k) h
  have ci : Function.Injective (conj ∘ u) := Complex.conjAe.injective.comp inj
  rw [coeff_self inj (mem_univ j),← show (conj ∘ u) i = u j from e,coeff_self ci (mem_univ i)] at eq
  exact eq

end Rotation

end CatLib.CyclotomicMean
