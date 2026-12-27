/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:32:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitPerron
public import CatLib.FusionCategory.Frobenius.TwoLabelOrbit

/-! # Small FP dimensions on two-label orbits

Failure forces every matrix that mixes the two labels to have off-diagonal
entry at least two and positive trace. Below FP dimension three there is
only one possible characteristic polynomial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

namespace Perron
local notation "M" => BalancedCover.signedCoefficient C

private theorem matrix_bound (t u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (p q b : ℕ) (hb : 2 ≤ b) (trace : 1 ≤ p+q)
    (r : t*u = p*u + b*v) (s : t*v = b*u + q*v) :
    3 ≤ t ∨ t^2 = t + 4 ∧ b = 2 ∧ p+q = 1 := by
  have bp : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hp : (p : ℝ) ≤ t := (mul_le_mul_iff_left₀ hu).mp (by rw [r]; exact le_add_of_nonneg_right (by positivity))
  have hq : (q : ℝ) ≤ t := (mul_le_mul_iff_left₀ hv).mp (by rw [s]; exact le_add_of_nonneg_left (by positivity))
  have det : (t-p)*(t-q) = (b : ℝ)^2 := by
    apply mul_right_cancel₀ hu.ne'
    linear_combination (t-q)*r + (b : ℝ)*s
  have h : (p : ℝ) + q + 2*b ≤ 2*t := by
    by_contra! gt
    have h₁ : 0 ≤ 2*t-p-q := by linarith
    nlinarith [sq_nonneg ((p : ℝ)-q)]
  by_cases ht : 3 ≤ t
  · exact Or.inl ht
  have lim : p+q+2*b < 6 := by exact_mod_cast (show (p : ℝ)+q+2*b < 6 by linarith)
  have b2 : b = 2 := by omega
  have e : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  refine Or.inr ⟨?_,b2,by omega⟩
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [b2] at det <;> norm_num at det <;> nlinarith

theorem pair_row {n : ℕ} (i j : I) (e : i ≠ j) (h : piece C n i = {i,j})
    (z : I) (hz : z ∈ (B).upperCentralSeries n) :
      f z * f i = N z i i * f i + N z i j * f j := by
    rw [← row,← add_sum_erase _ _ (mem_univ i),
      sum_eq_single_of_mem j (mem_erase.mpr ⟨e.symm,mem_univ _⟩)]
    intro k hk neq
    by_cases zero : N z i k = 0
    · simp [zero]
    have r : k ∈ piece C n i := ⟨z,hz,(occurs ..).mpr zero⟩
    rw [h] at r
    exact ((show k = i ∨ k = j from r).elim (mem_erase.mp hk).1 neq).elim

theorem pair_crossing {n : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (ob : PairObstruction n x)
    (ha : a ∈ (B).upperCentralSeries n) (mix : (B).Occurs a x y) :
    3 ≤ f a ∨ (f a ^ 2 = f a + 4 ∧ |M a x y| = 2) := by
  let m (i j : I) := fusionMultiplicity ℂ a.rep i.rep j.rep
  have hb : 2 ≤ m x y := by
    have pos : m x y ≠ 0 := Nat.cast_ne_zero.mp (show (m x y : ℝ) ≠ 0 from (occurs ..).mp mix)
    have bd := BalancedCover.signedCoefficient_bounds C a x y
    change |M a x y| ≤ (m x y : ℤ) ∧ M a x y ≡ (m x y : ℤ) [ZMOD 2] at bd
    by_contra! low
    rw [abs_le,Int.ModEq] at bd
    have one : M a x y = 1 ∨ M a x y = -1 := by omega
    apply ob y a ne pair ha (by omega)
    rcases one with e | e <;> simp [e]
  have trace : 1 ≤ m x x + m y y := by
    by_contra! zero
    have p := (BalancedCover.signedCoefficient_bounds C a x x).1
    have q := (BalancedCover.signedCoefficient_bounds C a y y).1
    change |M a x x| ≤ (m x x : ℤ) at p
    change |M a y y| ≤ (m y y : ℤ) at q
    rw [abs_le] at p q
    have b : M a x y = 0 := by
      by_contra nz
      apply ob y a ne pair ha nz
      rw [show M a y y - M a x x = 0 by omega]
      exact dvd_zero _
    apply mul_ne_zero ((signed_weights C).nonzero a) ((signed_weights C).nonzero x)
    rw [simpleDimension_product]
    refine sum_eq_zero fun i _ => ?_
    suffices M a x i = 0 by simp [this]
    by_contra nz
    have h : i ∈ piece C n x := ⟨a,ha,(signed_weights C).support a x i (by exact_mod_cast nz)⟩
    rw [pair] at h
    rcases (show i = x ∨ i = y from h) with e | e <;> subst i <;> omega
  have hy : y ∈ piece C n x := ⟨a,ha,mix⟩
  have eq : piece C n y = piece C n x := orbit_eq (B) (closed_stage (B) n) hy
  have pair' : piece C n y = {y,x} := by rw [eq,pair,Set.pair_comm]
  have s := pair_row y x ne.symm pair' (fusionDualClass ℂ a) ((closed_stage (B) n).dual ha)
  rw [f_dual,dual,dual,add_comm] at s
  rcases matrix_bound _ _ _ (pos x) (pos y) (m x x) (m y y) (m x y) hb trace
      (pair_row x y ne pair a ha) s with h | ⟨h,hb2,tr⟩
  · exact .inl h
  refine .inr ⟨h,?_⟩
  have nz : M a x y ≠ 0 := by
    intro z
    have eq := (two_label_equation ne pair ha).2
    rw [z,Int.cast_zero,zero_mul] at eq
    have same : M a y y = M a x x := by
      have q := (mul_eq_zero.mp eq.symm).resolve_right
        (div_ne_zero ((signed_weights C).nonzero y) ((signed_weights C).nonzero x))
      exact_mod_cast sub_eq_zero.mp q
    have p : M a x x ≡ (m x x : ℤ) [ZMOD 2] := (BalancedCover.signedCoefficient_bounds C a x x).2
    have q : M a y y ≡ (m y y : ℤ) [ZMOD 2] := (BalancedCover.signedCoefficient_bounds C a y y).2
    rw [Int.ModEq] at p q
    omega
  have bd := BalancedCover.signedCoefficient_bounds C a x y
  change |M a x y| ≤ (m x y : ℤ) ∧ M a x y ≡ (m x y : ℤ) [ZMOD 2] at bd
  rw [abs_le,Int.ModEq] at bd
  rw [abs_eq (by decide : (0 : ℤ) ≤ 2)]
  omega

/-- Every small actor preserves each label. Even one nonintegral small
dimension in the stage is therefore enough to eliminate the pair. -/
theorem pair_scalar {n : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (ob : PairObstruction n x)
    (ha : a ∈ (B).upperCentralSeries n) (small : f a < 3 ∧ f a ^ 2 ≠ f a + 4) :
    ActsByCopies C x a := by
  intro j occ
  have h : j ∈ piece C n x := ⟨a,ha,occ⟩
  rw [pair] at h
  rcases (show j = x ∨ j = y from h) with r | r
  · exact r
  have cross := pair_crossing ne pair ob ha (show (B).Occurs a x y from r ▸ occ)
  exact (cross.elim small.1.not_ge (fun h => small.2 h.1)).elim

theorem pair_dimension {n : ℕ} {x y a : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (ob : PairObstruction n x)
    (ha : a ∈ (B).upperCentralSeries n) (small : f a < 3 ∧ f a ^ 2 ≠ f a + 4) :
    f a = 1 ∨ f a = 2 := by
  have eq : f a = N a x x := by
    apply mul_right_cancel₀ (pos x).ne'
    rw [← row,sum_eq_single_of_mem x (mem_univ _)]
    intro j _ hj
    have z : N a x j = 0 := by
      by_contra nz
      exact hj (pair_scalar ne pair ob ha small _ ((occurs ..).mpr nz))
    rw [z,zero_mul]
  let m := fusionMultiplicity ℂ a.rep x.rep x.rep
  have val : f a = m := eq
  have lt : m < 3 := by exact_mod_cast (val ▸ small.1 : (m : ℝ) < 3)
  have gt : 0 < m := by exact_mod_cast (val ▸ pos a : 0 < (m : ℝ))
  rw [val]
  interval_cases m <;> norm_num

/-- A bad pair requires a large generator even when the large objects
of the stage occur only as summands of long products. -/
theorem pair_generator {n : ℕ} {x y : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y}) (ob : PairObstruction n x)
    {G : Set I} (inside : G ⊆ (B).upperCentralSeries n)
    (gen : (B).upperCentralSeries n ⊆ (B).Generated G) :
    ∃ a ∈ G, 3 ≤ f a ∨ f a ^ 2 = f a + 4 := by
  by_contra no
  have no' (a : I) (ha : a ∈ G) (h : 3 ≤ f a ∨ f a ^ 2 = f a + 4) := no ⟨a,ha,h⟩
  have sub : G ⊆ {i | (scalarActors C x).mem i} := by
    intro a ha
    have small : f a < 3 ∧ f a ^ 2 ≠ f a + 4 :=
      ⟨lt_of_not_ge fun h => no' a ha (.inl h),fun h => no' a ha (.inr h)⟩
    exact ⟨pair_scalar ne pair ob (inside ha) small,
      pair_scalar ne pair ob ((closed_stage (B) n).dual (inside ha)) (by rwa [f_dual])⟩
  obtain ⟨a,ha,h⟩ := (show y ∈ piece C n x by rw [pair]; simp)
  exact ne (((B).generated_subset (closed_labels (scalarActors C x)) sub (gen ha)).1 y h).symm

/-- For a pair the first power of the global dimension suffices. -/
theorem pair_global_ratio {n : ℕ} {x y : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y})
    {G : Set I} (inside : G ⊆ (B).upperCentralSeries n)
    (gen : (B).upperCentralSeries n ⊆ (B).Generated G)
    (small : ∀ a ∈ G, f a < 3 ∧ f a ^ 2 ≠ f a + 4)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ (s x)) := by
  have no : ¬ PairObstruction n x := by
    intro ob
    obtain ⟨a,ha,h⟩ := pair_generator ne pair ob inside gen
    exact h.elim (small a ha).1.not_ge (small a ha).2
  unfold PairObstruction at no
  push Not at no
  obtain ⟨z,a,nz,pz,ha,hb,hc⟩ := no
  obtain ⟨k,e⟩ := global_eq C s n x
  rw [e,norm_eq C s,mul_div_assoc]
  apply (isIntegral_natCast k).mul
  rw [weight,mass,sum_div]
  apply IsIntegral.sum
  intro j hj
  have h := (mem_filter.mp hj).2
  rw [pz] at h
  rw [← div_pow]
  apply IsIntegral.pow
  rcases (show j = x ∨ j = z from h) with rfl | rfl
  · rw [div_self ((signed_weights C).nonzero j)]
    exact isIntegral_one
  exact (two_label_units nz pz ha hb hc).1

open RankThree

/-- None of the five categorifiable tables of rank three has the
exceptional Perron root. -/
theorem rankThree_small (hr : Fintype.card I = 3) (i : I) :
    f i < 3 ∧ f i ^ 2 ≠ f i + 4 := by
  obtain ⟨a,e,he⟩ := rankThreePresentation hr
  let w (i : Fin 3) := f (e i)
  have prod (j k : Fin 3) : w j * w k = ∑ l, (table a j k l : ℝ) * w l := by
    change f (e j) * f (e k) = _
    rw [← he,← row (e j) (e k),← e.sum_comp]
    rfl
  have h := prod 0 0
  have unit : w 0 = 1 := by
    apply mul_right_cancel₀ (show w 0 ≠ 0 from (pos _).ne')
    cases a <;> simpa [Fin.sum_univ_three,table,selfDualTable,RankThree.pointedTable, FusionTable.ofAdd] using h
  have xx := prod 1 1
  have xy := prod 1 2
  have yy := prod 2 2
  have pa : 0 < w 1 := pos _
  have pb : 0 < w 2 := pos _
  obtain ⟨j,rfl⟩ := e.surjective i
  change w j < 3 ∧ w j ^ 2 ≠ w j + 4
  have low (t : ℝ) (ht : 0 < t) (le : t ≤ 5/2) : t < 3 ∧ t ^ 2 ≠ t + 4 := by
    constructor <;> nlinarith
  have ng (m : ℕ) (hm : m ≤ 2) (eq : table a = selfDualTable 1 0 m 0) :
      w j < 3 ∧ w j ^ 2 ≠ w j + 4 := by
    simp [eq,selfDualTable,Fin.sum_univ_three,unit] at xx xy
    have y : w 2 = 1 := mul_left_cancel₀ pa.ne' (xy.trans (mul_one _).symm)
    rw [y] at xx
    fin_cases j
    · norm_num [unit]
    · have h : (m : ℝ) ≤ 2 := by exact_mod_cast hm
      have lt : w 1 < 3 := by nlinarith
      refine ⟨lt,fun bad => ?_⟩
      change w 1 ^ 2 = w 1 + 4 at bad
      interval_cases m <;> norm_num at xx <;> nlinarith
    · norm_num [y]
  cases a with
  | ising => exact ng 0 (by decide) rfl
  | repS3 => exact ng 1 (by decide) rfl
  | evenE6 => exact ng 2 (by decide) rfl
  | pointed =>
    norm_num [table,RankThree.pointedTable, FusionTable.ofAdd,Fin.sum_univ_three,unit] at xx xy yy
    have ab : w 1 = w 2 := by nlinarith
    have wa : w 1 = 1 := by nlinarith
    fin_cases j <;> norm_num [unit,wa,ab.symm.trans wa]
  | evenSU2Five =>
    simp [table,selfDualTable,Fin.sum_univ_three,unit] at xx xy yy
    have h : w 2 ≤ w 1 := by nlinarith
    have ha : w 1 ≤ 5/2 := by nlinarith
    fin_cases j
    · norm_num [unit]
    · exact low _ pa ha
    · exact low _ pb (h.trans ha)


attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

theorem rankThree_actor (E : ClosedSimpleClasses ℂ C)
    (hr : Nat.card (SimpleClass E.Category) = 3) {a : I} (ha : E.mem a) :
    f a < 3 ∧ f a ^ 2 ≠ f a + 4 := by
  let := SimpleClass.fintype ℂ E.Category
  rw [Nat.card_eq_fintype_card] at hr
  obtain ⟨j,hj⟩ := E.simpleEquiv.surjective ⟨a,ha⟩
  let F : E.Category ⥤ C := E.property.ι
  have e : a.rep ≅ F.obj j.rep := by
    have t := E.underlyingRepIso j
    rw [hj] at t
    exact t
  have eq : f a = f j := by
    unfold f
    rw [fusionFPDim_iso ℂ e,fusionFPDim_map ℂ F (fun X Y => Iso.refl _) (Iso.refl _)]
  rw [eq]
  exact rankThree_small hr j

/-- The generating rank-three subcategories need not coincide. -/
theorem pair_rankThree_generators {n : ℕ} {x y : I} (ne : x ≠ y)
    (pair : piece C n x = {x,y})
    {G : Set I} (inside : G ⊆ (B).upperCentralSeries n)
    (gen : (B).upperCentralSeries n ⊆ (B).Generated G)
    (localRank : ∀ a ∈ G, ∃ E : ClosedSimpleClasses ℂ C,
      E.mem a ∧ Nat.card (SimpleClass E.Category) = 3)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ (s x)) := by
  apply pair_global_ratio ne pair inside gen _ s
  intro a ha
  obtain ⟨E,h,r⟩ := localRank a ha
  exact rankThree_actor E r h

end Perron
end CatLib.Frobenius.Tower
