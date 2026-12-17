/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicProjection
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors

/-! # The five-part of a ten-element twist spectrum

In Lemma 8.2 of Palcoux a twist order divisible by 25 would give two
five-element orbits, each summing to zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Last
open scoped Classical goldenRatio
set_option maxHeartbeats 600000

variable {L : Type*} [Fintype L] (t : L → ℂ)

private theorem remove_factor (card : Fintype.card L = 10)
    (gal : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm L, ∀ i, σ (σ (t i)) = t (π i))
    (nz : ∑ i, t i ≠ 0) {M : ℕ} (pos : 0 < M) (dv : 5 ∣ M)
    (root : ∀ i, t i ^ (M*5) = 1) (i : L) : t i ^ M = 1 := by
  let s (j : L) := t j ^ M
  have five (j : L) : s j ^ 5 = 1 := by simp only [s,← pow_mul, root]
  have sm (j : L) : s j ^ M = 1 := by
    obtain ⟨m,hm⟩ := dv
    rw [hm,pow_mul,five,one_pow]
  have co : M.Coprime (1+M) := Nat.coprime_add_self_right.mpr (by simp)
  obtain ⟨σ,pow⟩ := CyclotomicProjection.power_automorphism (Nat.mul_pos pos (by decide : 0 < 5))
    (Nat.coprime_mul_iff_left.mpr ⟨co,co.of_dvd_left dv⟩)
  obtain ⟨P,act⟩ := gal σ
  have moved (j : L) : t (P j) = t j * (s j)^2 := by
    rw [← act, pow (t j) (root j), map_pow, pow (t j) (root j)]
    rw [pow_add, pow_one, pow_add, pow_one]
    change t j * s j * (t j * s j) ^ M = _
    rw [mul_pow,sm,mul_one,sq,mul_assoc]
  have step (j : L) : s (P j) = s j := by
    change t (P j) ^ M = _
    rw [moved,mul_pow,pow_right_comm (s j),sm,one_pow,mul_one]
  have iter (j : L) (a : ℕ) :
      t (P^[a] j) = t j * (s j ^ 2)^a ∧ s (P^[a] j) = s j := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply',moved,step,ih.1,ih.2,pow_succ,mul_assoc]
      exact ⟨rfl,rfl⟩
  by_contra bad
  have prim : IsPrimitiveRoot (s i) 5 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one (five i))).resolve_left
      (fun h => bad (orderOf_eq_one_iff.mp h))
  obtain ⟨τ,two⟩ := CyclotomicProjection.power_automorphism (by decide : 0 < 5)
    (by decide : Nat.Coprime 5 2)
  obtain ⟨Q,act'⟩ := gal τ
  have other : s (Q i) = s i ^ 4 := by
    change t (Q i) ^ M = _
    rw [← act',← map_pow,← map_pow]
    change τ (τ (s i)) = _
    rw [two _ (five _), map_pow, two _ (five _), ← pow_mul]
  let u : Fin 2 → L := ![i,Q i]
  have sep : Function.Injective (fun b => s (u b)) := by
    have ne : s (Q i) ≠ s i := by
      rw [other]
      intro h
      have : (4 : ℕ) = 1 := prim.pow_inj (by decide) (by decide) (h.trans (pow_one _).symm)
      contradiction
    intro a b
    fin_cases a <;> fin_cases b <;> simp [u,ne,Ne.symm ne]
  have all (b : Fin 2) : IsPrimitiveRoot (s (u b) ^ 2) 5 := by
    apply IsPrimitiveRoot.pow_of_coprime _ _ (by decide)
    fin_cases b
    · exact prim
    · change IsPrimitiveRoot (s (Q i)) 5
      rw [other]
      exact prim.pow_of_coprime 4 (by decide)
  let F (p : Fin 2 × Fin 5) := P^[p.2.val] (u p.1)
  have inj : Function.Injective F := by
    rintro ⟨a,j⟩ ⟨b,k⟩ eq
    have hs := congrArg s eq
    have ht := congrArg t eq
    simp only [F,(iter _ _).1,(iter _ _).2] at hs ht
    have := sep hs
    subst b
    have tn : t (u a) ≠ 0 := by
      intro h
      simpa [h,Nat.ne_of_gt (Nat.mul_pos pos (by decide : 0 < 5))] using root (u a)
    have : j.val = k.val := (all a).pow_inj j.isLt k.isLt (mul_left_cancel₀ tn ht)
    rw [Fin.ext this]
  let E := Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj,by simp [card]⟩)
  apply nz
  rw [← E.sum_comp t,Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ => ?_
  change ∑ j : Fin 5, t (P^[j.val] (u b)) = 0
  simp only [(iter _ _).1,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range, (all b).geom_sum_eq_zero (by decide),mul_zero]

theorem period (card : Fintype.card L = 10) (roots : ∃ N : ℕ, 0 < N ∧ ∀ i, t i ^ N = 1)
    (gal : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm L, ∀ i, σ (σ (t i)) = t (π i))
    (nz : ∑ i, t i ≠ 0) :
    ∃ M : ℕ, 0 < M ∧ M.Coprime 5 ∧ ∀ i, t i ^ (M*5) = 1 := by
  have ex : ∃ M : ℕ, 0 < M ∧ ∀ i, t i ^ (M*5) = 1 := by
    obtain ⟨n,h,r⟩ := roots
    exact ⟨n,h,fun i => by rw [pow_mul,r,one_pow]⟩
  obtain ⟨pos,root⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,pos,?_,root⟩
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
  intro dv
  have lower := remove_factor t card gal nz pos dv root
  obtain ⟨m,h⟩ := dv
  have alt : 0 < m ∧ ∀ i, t i ^ (m*5) = 1 :=
    ⟨by omega, fun i => by rw [mul_comm,← h,lower]⟩
  have := Nat.find_min' ex alt
  omega


def refl : Fin 5 → Fin 5 := ![0,4,3,2,1]

/-- Removing the fifth-root component leaves a phase fixed by a
power automorphism that squares the fifth roots. -/
structure Layer (w : ℂ) where
  r : L → Fin 5
  v : L → ℂ
  σ : ℂ ≃ₐ[ℚ] ℂ
  π : Equiv.Perm L
  decomp : ∀ i, t i = v i * w ^ (r i).val
  norm : ∀ i, ‖v i‖ = 1
  fixed : ∀ i, σ (v i) = v i
  square : σ w = w^2
  move : ∀ i, r (π i) = refl (r i)
  stable : ∀ i, v (π i) = v i

theorem layer {w : ℂ} (prim : IsPrimitiveRoot w 5) (card : Fintype.card L = 10)
    (roots : ∃ N : ℕ, 0 < N ∧ ∀ i, t i ^ N = 1)
    (gal : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm L, ∀ i, σ (σ (t i)) = t (π i))
    (nz : ∑ i, t i ≠ 0) : Nonempty (Layer t w) := by
  obtain ⟨M,hM,co,period⟩ := period t card roots gal nz
  obtain ⟨k,kM,k5⟩ := Nat.chineseRemainder co 1 2
  have cop : (M*5).Coprime k := Nat.coprime_mul_iff_left.mpr ⟨
    (Nat.coprime_of_mul_modEq_one 1 (by simpa using kM)).symm,
    (Nat.coprime_of_mul_modEq_one 3 ((k5.mul_right 3).trans (by decide))).symm⟩
  obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (Nat.mul_pos hM (by decide)) cop
  have sw : σ w = w^2 := by
    rw [act w (by rw [mul_comm,pow_mul,prim.pow_eq_one,one_pow])]
    exact pow_eq_pow_of_modEq k5 prim.pow_eq_one
  have pm := prim.pow_of_coprime M co
  have exists_r (i : L) : ∃ a : Fin 5, (w^M)^a.val = t i ^ M := by
    obtain ⟨a,lt,e⟩ := pm.eq_pow_of_pow_eq_one (show (t i ^ M)^5 = 1 by rw [← pow_mul,period])
    exact ⟨⟨a,lt⟩,e⟩
  choose r hr using exists_r
  let v (i : L) := t i / w ^ (r i).val
  have wn := prim.ne_zero (by decide)
  have decomp (i : L) : t i = v i * w ^ (r i).val := (div_mul_cancel₀ _ (pow_ne_zero _ wn)).symm
  have vr (i : L) : v i ^ M = 1 := by
    dsimp only [v]
    rw [div_pow,pow_right_comm w,← hr,div_self (pow_ne_zero _ (pow_ne_zero _ wn))]
  have fixed (i : L) : σ (v i) = v i := by
    rw [act (v i) (by rw [pow_mul,vr,one_pow])]
    exact (pow_eq_pow_of_modEq kM (vr i)).trans (pow_one _)
  obtain ⟨P,move⟩ := gal σ
  have eq (i : L) : t (P i) = v i * w ^ (refl (r i)).val := by
    rw [← move,decomp,map_mul,fixed,map_pow,sw,map_mul,fixed,map_pow,map_pow,sw,
      ← pow_mul,← pow_mul]
    exact congrArg (v i * ·) (pow_eq_pow_of_modEq
      ((show ∀ j, 2*(2*Fin.val j) ≡ (refl j).val [MOD 5] by decide) (r i)) prim.pow_eq_one)
  have shift (i : L) : r (P i) = refl (r i) := by
    apply Fin.ext
    apply pm.pow_inj (r (P i)).isLt (refl (r i)).isLt
    rw [hr,eq,mul_pow,vr,one_mul,pow_right_comm]
  refine ⟨r,v,σ,P,decomp,(fun i => Complex.norm_eq_one_of_pow_eq_one (vr i) hM.ne'),fixed,sw,shift,?_⟩
  intro i
  have h := (decomp (P i)).symm.trans (eq i)
  rw [shift] at h
  exact mul_right_cancel₀ (pow_ne_zero _ wn) h

end CatLib.MoritaClassification.Palcoux.Last
