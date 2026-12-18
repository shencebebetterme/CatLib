/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:29:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitIdealTest

/-! # Local vanishing of normalized orbit coefficients -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
open scoped NumberField
local notation "Zbar" => integralClosure ℤ ℂ

theorem local_fraction {R : Type*} [CommRing R] [IsDedekindDomain R]
    {Q : Ideal R} (proper : Q ≠ ⊤) {a b : R} (ha : a ≠ 0)
    (force : ∀ t, b ∣ t * a → t ∈ Q) :
    ∃ u ∉ Q, ∃ v ∈ Q, u * b = a * v := by
  let J := Ideal.span {a} ⊔ Ideal.span {b}
  have ma : a ∈ J := Submodule.mem_sup_left (Ideal.subset_span rfl)
  have mb : b ∈ J := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have pos : 0 < J := bot_lt_iff_ne_bot.mpr fun z => ha (Ideal.mem_bot.mp (z ▸ ma))
  obtain ⟨S,es⟩ := Ideal.dvd_span_singleton.mpr ma
  obtain ⟨U,eu⟩ := Ideal.dvd_span_singleton.mpr mb
  have le : U ≤ Q := by
    intro t ht
    apply force
    rw [mul_comm,← Ideal.mem_span_singleton,eu]
    exact Ideal.mul_mem_mul ma ht
  have no : ¬ S ≤ Q := by
    intro sub
    apply proper
    apply top_unique
    rw [← mul_le_mul_iff_of_pos_left pos,← Ideal.one_eq_top,mul_one]
    have eq : J * (S ⊔ U) = J := by rw [Ideal.mul_sup,← es,← eu]
    exact le_trans eq.ge (mul_le_mul_right (sup_le sub le) J)
  obtain ⟨u,hu,out⟩ := Set.not_subset.mp no
  have dv : a ∣ u * b := by
    rw [mul_comm,← Ideal.mem_span_singleton,es]
    exact Ideal.mul_mem_mul mb hu
  obtain ⟨v,e⟩ := dv
  exact ⟨u,out,v,force v (by rw [mul_comm,← e];exact dvd_mul_left _ _),e⟩

def Vanishes (P : Ideal (Zbar)) (z : ℂ) : Prop :=
  ∃ u ∉ P, ∃ v ∈ P, (u : ℂ) * z = (v : ℂ)

theorem vanishing_sum {P : Ideal (Zbar)} (pr : P.IsPrime)
    {J : Type*} (S : Finset J) (f : J → ℂ) (all : ∀ j, Vanishes P (f j)) :
    Vanishes P (∑ j ∈ S, f j) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,fun e => pr.ne_top (P.eq_top_of_isUnit_mem e isUnit_one),0,P.zero_mem,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨u,hu,v,hv,e⟩ := all j
    obtain ⟨r,hr,t,ht,g⟩ := ih
    refine ⟨u*r,fun e => (pr.mem_or_mem e).elim hu hr,r*v+u*t,
      P.add_mem (P.mul_mem_left _ hv) (P.mul_mem_left _ ht),?_⟩
    simp only [sum_insert hj,Subalgebra.coe_mul,Subalgebra.coe_add]
    linear_combination (r : ℂ) * e + (u : ℂ) * g

theorem Vanishes.rational {P : Ideal (Zbar)} (pm : P.IsMaximal) {l : ℕ}
    (pr : l.Prime) (mem : (l : Zbar) ∈ P) {q : ℚ} (van : Vanishes P q) :
    (l : ℤ) ∣ q.num := by
  obtain ⟨u,hu,v,hv,e⟩ := van
  have eq : u * (q.num : Zbar) = (q.den : Zbar) * v := by
    apply Subtype.ext
    have num : (q.num : ℂ) = (q.den : ℂ) * (q : ℂ) := by exact_mod_cast q.den_mul_eq_num.symm
    change ((u * (q.num : Zbar) : Zbar) : ℂ) = _
    push_cast
    rw [num,mul_left_comm,e]
  have hit : (q.num : Zbar) ∈ P :=
    (pm.isPrime.mem_or_mem (eq.symm ▸ P.mul_mem_left (q.den : Zbar) hv)).resolve_left hu
  by_contra no
  obtain ⟨a,b,e⟩ := (Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mpr no
  have one : (1 : Zbar) ∈ P := by
    have h' : (a : Zbar)*l + (b : Zbar)*q.num = 1 := by exact_mod_cast e
    rw [← h']
    exact P.add_mem (P.mul_mem_left _ mem) (P.mul_mem_left _ hit)
  exact pm.ne_top (P.eq_top_of_isUnit_mem one isUnit_one)

end CatLib.Frobenius.Tower.OrbitDegree
