/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:36:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitGeneration

/-! # A square divisor from a single integral actor

On a pair the two Perron gaps have product equal to the square
of the crossing multiplicity. The reduced denominators of their
ratios to the crossing contribute square divisors to the opposite
gaps. Only the dimension of the chosen actor has to be integral.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C


local notation "M" => fusionMultiplicity ℂ
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)


private theorem clear_gap {b u v m : ℕ} (pos : 0 < b) (eq : b*b = u*v)
    (clear : ∀ k : ℕ, 0 < k → k^2 ∣ v → k ∣ m) : b ∣ m*u := by
  obtain ⟨a,c,cop,hb,hu⟩ := Nat.exists_coprime b u
  have hg := Nat.gcd_pos_of_pos_left u pos
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hb ▸ pos : 0 < a * Nat.gcd b u)
  have e : a^2 * Nat.gcd b u = c * v := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc
      _ = (a * Nat.gcd b u) * (a * Nat.gcd b u) := by ring
      _ = c * v * Nat.gcd b u := by rw [← hb,eq,mul_right_comm c,← hu]
  have dv : a^2 ∣ v := (cop.pow_left 2).dvd_of_dvd_mul_left ⟨_,e.symm⟩
  obtain ⟨k,hk⟩ := clear a ha dv
  refine ⟨k*c,?_⟩
  calc
    _ = a*k * (c * Nat.gcd b u) := by rw [← hu,hk]
    _ = b*(k*c) := by
      conv_rhs => rw [hb]
      ring

private theorem pivot_row {n : ℕ} {i j a : I} (ne : i ≠ j)
    (pair : piece C n i = {i,j}) (ha : a ∈ (B).upperCentralSeries n) :
    δ a * δ i = M a.rep i.rep i.rep * δ i + M a.rep i.rep j.rep * δ j := by
  change pivotalDimension ℂ p a.rep * pivotalDimension ℂ p i.rep = _
  rw [← pivotalDimension_tensor,pivotalDimension_sum_simples ℂ p (a.rep ⊗ i.rep),
    ← add_sum_erase _ _ (mem_univ i),sum_eq_single_of_mem j (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)]
  · rfl
  intro k hk neq
  have z : M a.rep i.rep k.rep = 0 := by
    by_contra nz
    have hit : k ∈ piece C n i := ⟨a,ha,(Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr nz)⟩
    rw [pair] at hit
    exact (show k = i ∨ k = j from hit).elim (mem_erase.mp hk).1 neq
  change (M a.rep i.rep k.rep : ℂ) * _ = _
  rw [z,Nat.cast_zero,zero_mul]

include hs in
theorem of_ordinary_crossing (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (ha : a ∈ (B).upperCentralSeries (n+1))
    (mix : (B).Occurs a x y)
    (clear : (M a.rep x.rep y.rep : ℤ) ∣ (g : ℤ) *
      ((M a.rep y.rep y.rep : ℤ) - M a.rep x.rep x.rep)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  have pair' : piece C (n+1) y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C (n+1) x from ⟨a,ha,mix⟩),pair,Set.pair_comm]
  have r := pivot_row p ne pair ha
  have t := pivot_row p (a := fusionDualClass ℂ a) ne.symm pair' ((closed_stage (B) (n+1)).dual ha :
    fusionDualClass ℂ a ∈ (B).upperCentralSeries (n+1))
  have dual : δ (fusionDualClass ℂ a) = δ a :=
    (pivotalDimension_dual_conj p a).trans (sphericalDimension_real p hs a.rep)
  rw [dual,PrimeOrbit.dual_nat,PrimeOrbit.dual_nat] at t
  have nx : δ x ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)
  have eq : ((M a.rep x.rep y.rep : ℤ) : ℂ) * ((δ y / δ x)^2 - 1) =
      (((M a.rep y.rep y.rep : ℤ) - M a.rep x.rep x.rep : ℤ) : ℂ) * (δ y / δ x) := by
    push_cast
    field_simp
    linear_combination (δ x) * t - (δ y) * r
  have nb : M a.rep x.rep y.rep ≠ 0 :=
    Nat.cast_ne_zero.mp ((Perron.occurs ..).mp mix : Perron.N a x y ≠ 0)
  obtain ⟨k,hk⟩ := clear
  have int := two_label_scaled_integral (by exact_mod_cast nb : (M a.rep x.rep y.rep : ℤ) ≠ 0) eq hk
  rw [Int.cast_natCast] at int
  apply of_graded_ratio s ne pair
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [mul_pow,div_pow,← pivotal_square p hs,← pivotal_square p hs,← div_pow,← mul_pow]
  exact int.pow 2

open Perron

private theorem gaps {t p q b : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b)
    (r : (t : ℝ)*u = p*u + b*v) (s : (t : ℝ)*v = b*u + q*v) :
    p < t ∧ q < t ∧ b*b = (t-p)*(t-q) := by
  have hp : p < t := by
    have e : (p : ℝ) < t := (mul_lt_mul_iff_left₀ hu).mp (by rw [r]; exact lt_add_of_pos_right _ (by positivity))
    exact_mod_cast e
  have hq : q < t := by
    have e : (q : ℝ) < t := (mul_lt_mul_iff_left₀ hv).mp (by rw [s]; exact lt_add_of_pos_left _ (by positivity))
    exact_mod_cast e
  have det : ((t : ℝ)-p)*(t-q) = (b : ℝ)*b := by
    apply mul_right_cancel₀ hu.ne'
    linear_combination ((t : ℝ)-q)*r + (b : ℝ)*s
  refine ⟨hp,hq,?_⟩
  rw [← Nat.cast_inj (R := ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.le,Nat.cast_sub hq.le,det]

private theorem pair_gaps {n t : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C (n+1) x = {x,y}) (ha : a ∈ (B).upperCentralSeries (n+1))
    (mix : (B).Occurs a x y) (dim : f a = t) :
    M a.rep x.rep x.rep < t ∧ M a.rep y.rep y.rep < t ∧
      M a.rep x.rep y.rep * M a.rep x.rep y.rep =
        (t-M a.rep x.rep x.rep)*(t-M a.rep y.rep y.rep) := by
  let b := M a.rep x.rep y.rep
  have bp : 0 < b := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ((occurs ..).mp mix : N a x y ≠ 0))
  have pair' : piece C (n+1) y = {y,x} := by
    rw [(piece_eq_iff _ _ _).mpr (show y ∈ piece C (n+1) x from ⟨a,ha,mix⟩),pair,Set.pair_comm]
  have r := pair_row x y ne pair a ha
  have r' := pair_row y x ne.symm pair' (fusionDualClass ℂ a) ((closed_stage (B) _).dual ha)
  rw [f_dual,dual,dual,add_comm] at r'
  simp only [dim,N] at r r'
  exact gaps (pos x) (pos y) bp r r'

include hs in
/-- The square of an integer not dividing the grading order must
divide at least one of the two positive Perron gaps. -/
theorem actor_square (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n t : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (ha : a ∈ (B).upperCentralSeries (n+1)) (mix : (B).Occurs a x y)
    (dim : f a = t)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    M a.rep x.rep x.rep < t ∧ M a.rep y.rep y.rep < t ∧
      ∃ k : ℕ, 0 < k ∧ ¬ k ∣ g ∧
        (k^2 ∣ t - M a.rep x.rep x.rep ∨ k^2 ∣ t - M a.rep y.rep y.rep) := by
  let b := M a.rep x.rep y.rep
  let u := M a.rep x.rep x.rep
  let v := M a.rep y.rep y.rep
  have bp : 0 < b := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ((occurs ..).mp mix : N a x y ≠ 0))
  obtain ⟨pu,pv,eq⟩ := pair_gaps ne pair ha mix dim
  refine ⟨pu,pv,?_⟩
  by_contra no
  have left : b ∣ g*(t-u) := clear_gap bp eq (fun k hk dv =>
    Classical.byContradiction fun miss => no ⟨k,hk,miss,.inr dv⟩)
  have right : b ∣ g*(t-v) := clear_gap bp (eq.trans (mul_comm ..)) (fun k hk dv =>
    Classical.byContradiction fun miss => no ⟨k,hk,miss,.inl dv⟩)
  apply fail
  apply of_ordinary_crossing p hs s ne pair ha mix
  have sub := dvd_sub (show (b : ℤ) ∣ ((g*(t-u) : ℕ) : ℤ) by exact_mod_cast left)
    (show (b : ℤ) ∣ ((g*(t-v) : ℕ) : ℤ) by exact_mod_cast right)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub pu.le,Nat.cast_sub pv.le,← mul_sub,
    sub_sub_sub_cancel_left] at sub
  exact sub

private theorem min_square {k : ℕ} (hk : 0 < k) (miss : ¬ k ∣ g) :
    (if Even g then 9 else 4) ≤ k^2 := by
  have one : k ≠ 1 := fun h => miss (h.symm ▸ one_dvd _)
  split
  next even =>
    have two : k ≠ 2 := fun h => miss (h.symm ▸ even_iff_two_dvd.mp even)
    nlinarith [show 3 ≤ k by omega]
  nlinarith [show 2 ≤ k by omega]

include hs in
theorem actor_lower_bound (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n t : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (ha : a ∈ (B).upperCentralSeries (n+1)) (mix : (B).Occurs a x y)
    (dim : f a = t)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    (if Even g then 9 else 4) ≤ t := by
  obtain ⟨p₀,q₀,k,hk,miss,div⟩ := actor_square p hs s ne pair ha mix dim fail
  have le : k^2 ≤ t := div.elim
    (fun e => (Nat.le_of_dvd (Nat.sub_pos_of_lt p₀) e).trans (Nat.sub_le ..))
    (fun e => (Nat.le_of_dvd (Nat.sub_pos_of_lt q₀) e).trans (Nat.sub_le ..))
  exact (min_square hk miss).trans le

open IntrinsicSphericalization

/-- In the pseudo-unitary case the gap is determined by which
quotient fails, without a choice between the two eigenvalues. -/
theorem pseudo_actor_square (pu : IsPseudoUnitary C)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n t : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (ha : a ∈ (B).upperCentralSeries (n+1)) (mix : (B).Occurs a x y)
    (dim : f a = t)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ k : ℕ, 0 < k ∧ ¬ k ∣ g ∧ k^2 ∣ t - M a.rep y.rep y.rep := by
  let b := M a.rep x.rep y.rep
  let u := M a.rep x.rep x.rep
  have bp : 0 < b := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp ((occurs ..).mp mix : N a x y ≠ 0))
  obtain ⟨hp,_,eq⟩ := pair_gaps ne pair ha mix dim
  by_contra no
  have div : b ∣ g*(t-u) := clear_gap bp eq (fun k hk dv =>
    Classical.byContradiction fun miss => no ⟨k,hk,miss,dv⟩)
  obtain ⟨c,hc⟩ := div
  have er : (g : ℝ) * (f y / f x) = c := by
    have e : (g : ℝ) * ((t : ℝ) - u) = b * (c : ℝ) := by
      rw [← Nat.cast_sub hp.le]
      exact_mod_cast hc
    have r := pair_row x y ne pair a ha
    rw [dim] at r
    change (t : ℝ)*f x = u*f x + b*f y at r
    rw [← mul_div_assoc,div_eq_iff (pos x).ne']
    apply mul_left_cancel₀ (by positivity : (b : ℝ) ≠ 0)
    linear_combination (f x)*e - (g : ℝ)*r
  have ec := congrArg Complex.ofReal er
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,f] at ec
  apply fail
  apply of_graded_ratio s ne pair
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [mul_pow,div_pow,← norm_eq C s,← norm_eq C s,squaredNorm_eq_fpDim_sq pu,
    squaredNorm_eq_fpDim_sq pu,← div_pow,← mul_pow,ec]
  exact (isIntegral_natCast _).pow 2

theorem weak_stage_nat (hw : IsWeaklyIntegralFusion (C := C) ℂ)
    {n : ℕ} {a : I} (ha : a ∈ (B).upperCentralSeries (n+1)) : ∃ t : ℕ, f a = t := by
  obtain ⟨z,hz⟩ := hw
  obtain ⟨D⟩ := (B).exists_dimension_grading (fusionBasedRingData_isFusion ℂ).2
    ⟨z,(fusionGlobalFPDim_eq_basedRing ℂ).symm.trans hz⟩
  have neut : (fusionUniversalGrading ℂ C).degree a = 1 := by
    apply ((B).universalDegree_eq_one_iff (fusionBasedRingData_isFusion ℂ).2 a).mpr
    refine (B).generated_subset (closed_ad (B) Set.univ) ?_ ha
    rintro k ⟨i,_,occ⟩
    exact .of_mem ⟨i,Set.mem_univ _,occ⟩
  obtain ⟨t,_,eq⟩ := D.multiple a
  have one : D.grading.degree a = 1 := by
    obtain ⟨φ,hφ,_⟩ := fusionUniversalGrading_lift ℂ C D.grading
    rw [← hφ,neut,map_one]
  refine ⟨t,?_⟩
  rw [one,D.neutral,Nat.cast_one,Real.sqrt_one,mul_one] at eq
  rw [f,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  exact eq

theorem weak_pair_bound (hw : IsWeaklyIntegralFusion (C := C) ℂ)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y a : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    (ha : a ∈ (B).upperCentralSeries (n+1)) (mix : (B).Occurs a x y)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    (if Even g then 9 else 4) + N a y y ≤ f a := by
  obtain ⟨t,dim⟩ := weak_stage_nat hw ha
  obtain ⟨k,hk,miss,dv⟩ := pseudo_actor_square (pseudoUnitary_of_weaklyIntegral hw) s ne pair ha mix dim fail
  have hq := (pair_gaps ne pair ha mix dim).2.1
  have le := (min_square hk miss).trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hq) dv)
  rw [dim,N]
  exact_mod_cast (Nat.add_le_of_le_sub hq.le le)


/-- The bound applies to generators of the acting stage. It is enough
to bound the dimension after subtracting the diagonal at y. -/
theorem weak_pair_generators (hw : IsWeaklyIntegralFusion (C := C) ℂ)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (ne : x ≠ y) (pair : piece C (n+1) x = {x,y})
    {G : Set I} (inside : G ⊆ (B).upperCentralSeries (n+1))
    (gen : (B).upperCentralSeries (n+1) ⊆ (B).Generated G)
    (small : ∀ a ∈ G, f a < (if Even g then 9 else 4) + N a y y) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  have scalar (a : I) (ha : a ∈ (B).upperCentralSeries (n+1))
      (le : f a < (if Even g then 9 else 4) + N a y y) : ActsByCopies C x a := by
    intro j occ
    have h : j ∈ piece C (n+1) x := ⟨a,ha,occ⟩
    rw [pair] at h
    exact (show j = x ∨ j = y from h).resolve_right fun e =>
      le.not_ge (weak_pair_bound hw s ne pair ha (e ▸ occ) fail)
  have sub : G ⊆ {i | (scalarActors C x).mem i} := by
    intro a ha
    exact ⟨scalar a (inside ha) (small a ha),
      scalar (fusionDualClass ℂ a) ((closed_stage (B) _).dual (inside ha))
        (by rw [f_dual,dual]; exact small a ha)⟩
  obtain ⟨a,ha,h⟩ := (show y ∈ piece C (n+1) x by rw [pair]; simp)
  exact ne (((B).generated_subset (closed_labels (scalarActors C x)) sub (gen ha)).1 y h).symm

end CatLib.Frobenius.Tower

namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Tower Tower.Perron
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- A two-label obstruction in a minimal weakly integral counterexample
of even grading order requires mixing simples of FP dimension at least ten. -/
theorem weak_minimal_pair_bound {E : Type 1} [Category.{0} E] [FusionCategory ℂ E]
    [Fintype (SimpleClass E)] (q : PivotalStructure E) (sphere : q.IsSpherical)
    (ih : Smaller (Fintype.card (SimpleClass E))) (hw : IsWeaklyIntegralFusion (C := E) ℂ)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ E)))
    (s : ∀ i : SimpleClass E, i.rep ≅ (doubleDual E).obj i.rep)
    {n : ℕ} {x y a : SimpleClass E} (pair : piece E (n+1) x = {x,y})
    (ha : a ∈ (fusionBasedRingData (C := E) ℂ).upperCentralSeries (n+1))
    (mix : (fusionBasedRingData (C := E) ℂ).Occurs a x y)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    10 ≤ f a := by
  let := fusionCategory_center ℂ E
  let := SimpleClass.fintype ℂ (Center E)
  obtain ⟨V,l,out,h⟩ := minimal_of_failure q sphere ih s x fail
  have nt : Nat.card (fusionUniversalGradingGroup ℂ E) ≠ 1 := by
    intro eq
    rw [eq] at even
    exact (by decide : ¬ Even 1) even
  have pos : (1 : ℝ) ≤ N a y y := by
    unfold N
    exact_mod_cast h.pair_positive nt out pair ha
  obtain ⟨i,hi,vi,_⟩ := h.prime.meets n x
  rw [pair] at hi
  have ne : x ≠ y := by
    intro e
    rw [← e,Set.pair_eq_singleton,Set.mem_singleton_iff] at hi
    exact out (hi ▸ vi)
  have le := weak_pair_bound hw s ne pair ha mix fail
  rw [ite_eq_left even] at le
  linarith

end CatLib.Frobenius
