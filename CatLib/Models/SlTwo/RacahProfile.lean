/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:34:22 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahSeriesFormula
public import CatLib.Models.SlTwo.RacahNormalization

/-! # Symmetries of the balanced Racah series

Translate the common origin of the four lower and four upper bounds
and order each list. The volume only uses pairwise distances. The
series picks up the parity of the translation. This identifies many
values without evaluating the quantum factorials.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah
set_option maxHeartbeats 1250000

def distanceProduct (k : ℕ) (l u : List ℤ) : ℝ :=
  (l.map fun a => (u.map fun b => fac k (a+b)).prod).prod

def balanced (k : ℕ) (l u : List ℤ) : ℝ :=
  ∑ᶠ n : ℤ, (-1 : ℝ)^n * (l.map fun a => invFact k (n+a)).prod *
    (u.map fun b => invFact k (b-n)).prod

/-- A zero lower offset and an upper offset `d` force every nonzero
summand of the translated series to lie between zero and `d`. -/
theorem balanced_eq_sum_of_bounds (k : ℕ) (l u : List ℤ) (d : ℤ)
    (zl : 0 ∈ l) (du : d ∈ u) :
    balanced k l u = ∑ n ∈ Finset.Icc 0 d, (-1 : ℝ)^n * (l.map fun a => invFact k (n+a)).prod *
      (u.map fun b => invFact k (b-n)).prod := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra z
    apply hn
    have h : (l.map fun a => invFact k (n+a)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨0,zl,by simp [invFact,z]⟩)
    simp only [h,mul_zero,zero_mul]
  · by_contra z
    apply hn
    have h : (u.map fun b => invFact k (b-n)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨d,du,by simp [invFact,z]⟩)
    simp only [h,mul_zero]

def amplitude (k : ℕ) (l u : List ℤ) : ℝ :=
  Real.sqrt (distanceProduct k l u) / qFactorial k (k+1) * balanced k l u

theorem amplitude_perm (k : ℕ) {l u l' u' : List ℤ} (a : l.Perm l') (b : u.Perm u') :
    amplitude k l u = amplitude k l' u' := by
  have d : distanceProduct k l u = distanceProduct k l' u' := by
    unfold distanceProduct
    have t : (fun i => (u.map fun j => fac k (i+j)).prod) =
             (fun i => (u'.map fun j => fac k (i+j)).prod) :=
      funext fun i => (b.map _).prod_eq
    rw [t]
    exact (a.map _).prod_eq
  unfold amplitude
  rw [d]
  congr 1
  apply finsum_congr
  intro n
  rw [(a.map fun i => invFact k (n+i)).prod_eq,(b.map fun i => invFact k (i-n)).prod_eq]

private theorem distance_translate (k : ℕ) (a b c d e f g h t : ℤ) :
    distanceProduct k [t-a,t-b,t-c,t-d] [e-t,f-t,g-t,h-t] = volume k a b c d e f g h := by
  have v (i j : ℤ) : t-i+(j-t) = j-i := by omega
  simp only [distanceProduct, List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,v,volume,block,mul_assoc]

private theorem series_translate (k : ℕ) (a b c d e f g h t : ℤ) :
    series k a b c d e f g h =
      (-1 : ℝ)^t * balanced k [t-a,t-b,t-c,t-d] [e-t,f-t,g-t,h-t] := by
  unfold series balanced
  rw [← finsum_comp_equiv (Equiv.addRight t),mul_finsum]
  apply finsum_congr
  intro n
  have i (x : ℤ) : n + (t-x) = n+t-x := by omega
  have j (x : ℤ) : x-t-n = x-(n+t) := by omega
  simp only [Equiv.coe_addRight,kernel,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,i,j,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  ac_rfl

def ordered (l : List ℤ) : List ℤ := List.insertionSort (· ≤ ·) l

def normalized (k : ℕ) (i j : ℝ) (a b c d e f g h : ℤ) : ℝ :=
  let t := max (max a b) (max c d)
  (-1 : ℝ)^(f+t) * Real.sqrt (i*j) *
    amplitude k (ordered [t-a,t-b,t-c,t-d]) (ordered [e-t,f-t,g-t,h-t])

theorem translation (k : ℕ) (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (a b c d e f g h : ℤ) :
    (-1 : ℝ)^f * Real.sqrt (i * j * volume k a b c d e f g h) /
      qFactorial k (k+1) * series k a b c d e f g h = normalized k i j a b c d e f g h := by
  let t := max (max a b) (max c d)
  rw [normalized,ordered,ordered,amplitude_perm k (List.perm_insertionSort _ _) (List.perm_insertionSort _ _)]
  rw [amplitude,distance_translate,series_translate k a b c d e f g h t,Real.sqrt_mul (mul_nonneg hi hj),
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  dsimp only [t]
  ring

theorem normalized_entry (k : ℕ) (a b c d x y : Weight k)
    (hab : (channels k).allows a b x) (hxc : (channels k).allows x c d)
    (hbc : (channels k).allows b c y) (hay : (channels k).allows a y d) :
    racahF k a b c d x y = (normalized k (qdim k x) (qdim k y)
      (((a.val : ℤ)+b.val+x.val)/2) (((x.val : ℤ)+c.val+d.val)/2)
      (((b.val : ℤ)+c.val+y.val)/2) (((a.val : ℤ)+y.val+d.val)/2)
      k (((a.val : ℤ)+b.val+c.val+d.val)/2) (((a.val : ℤ)+x.val+c.val+y.val)/2)
      (((b.val : ℤ)+x.val+d.val+y.val)/2) : ℝ) := by
  rw [racahF_eq_series k _ _ _ _ _ _ hab hxc hbc hay]
  exact congrArg Complex.ofReal (translation k _ _ (qdim_pos k x).le (qdim_pos k y).le _ _ _ _ _ _ _ _)

end CatLib.SlTwo.Racah
