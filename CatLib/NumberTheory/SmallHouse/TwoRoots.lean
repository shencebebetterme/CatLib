/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:57:21 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Energy

/-! # Sums of two roots of unity below the second Cassels gap -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {N n p m : ℕ} {x w : ℂ} {a : Fin p → ℂ}

theorem Short.scale {k : ℕ} (h : Short k x) (hw : IsOfFinOrder w) : Short k (w*x) := by
  obtain ⟨I,f,u,c,r,e⟩ := h
  exact ⟨I,f,fun i => w*u i,c,fun i => hw.mul (r i),by rw [e,mul_sum]⟩

theorem from_support (hw : IsOfFinOrder w) (e : x = eval w a)
    {k : ℕ} (h : (supportOf a).card ≤ k) (root : ∀ i, a i ≠ 0 → IsOfFinOrder (a i)) :
    Short k x := by
  let s := supportOf a
  refine ⟨s,inferInstance,fun i => w^i.val.val*a i.val,by simpa using h,
    fun i => hw.pow.mul (root _ (mem_filter.mp i.property).2),?_⟩
  rw [show (∑ i : s, w^i.val.val*a i.val) = ∑ i ∈ s, w^i.val*a i from
    sum_attach s (fun i => w^i.val*a i)]
  rw [e,eval]
  symm
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  rw [show a i = 0 by simpa [s,supportOf] using hi,mul_zero]

private theorem shift (hp : p.Prime) (hw : IsPrimitiveRoot w p) (a : Fin p → ℂ) (c : ℂ) :
    eval w a = eval w (fun i => a i - c) := by
  have z : ∑ i : Fin p, w^i.val = 0 := by
    rw [← sum_range (fun i => w^i)]
    exact hw.geom_sum_eq_zero hp.one_lt
  simp only [eval,mul_sub,sum_sub_distrib,← sum_mul,z,zero_mul,sub_zero]

private theorem complement (v : ℂ) (nz : v ≠ 0)
    (same : ∀ i ∈ supportOf a, a i = v) :
    supportOf (fun i => a i - v) = (supportOf a)ᶜ := by
  ext i
  by_cases h : a i = 0
  · simp [supportOf,h,nz]
  have hi : i ∈ supportOf a := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [mem_compl]
  simp only [hi,not_true_eq_false]
  simp [supportOf,same i hi]

namespace Sample
variable (A : Sample N)

theorem two_energy (hm : 0 < m) (hp : p.Prime) (hd : ¬p ∣ m) (dv : m*p ∣ N)
    (ha : ∀ i, a i ∈ R m) (hw : IsPrimitiveRoot w p) (e : x = eval w a)
    {i j : Fin p} (ij : i ≠ j) (s : supportOf a = {i,j}) :
    (p-1:ℝ)*A.mass x = (p-2:ℝ)*(A.mass (a i)+A.mass (a j)) + A.mass (a i-a j) := by
  have q := A.distance_formula hm hp hd dv ha hw e
  rw [energy,s,card_pair_eq_two_iff.mpr ij] at q
  have zero : A.mass 0 = 0 := by simp [mass]
  simp only [sum_pair ij,sub_self,zero,A.mass_sub_comm (a j) (a i)] at q
  norm_num at q
  linarith

private theorem two_different (hm : 0 < m) (hp : p.Prime) (hd : ¬p ∣ m) (dv : m*p ∣ N)
    (ha : ∀ i, a i ∈ R m) (hw : IsPrimitiveRoot w p) (e : x = eval w a)
    {i j : Fin p} (ij : i ≠ j) (s : supportOf a = {i,j}) (ne : a i ≠ a j)
    (p3 : 3 ≤ p) (small : A.mass x < 2) : Short 2 x := by
  have hi : a i ≠ 0 := (mem_filter.mp (show i ∈ supportOf a by simp [s])).2
  have hj : a j ≠ 0 := (mem_filter.mp (show j ∈ supportOf a by simp [s])).2
  have md := (dvd_mul_right m p).trans dv
  have me (l) := ring_mono md (ha l)
  have one := A.one_le_mass (me i) hi
  have two := A.one_le_mass (me j) hj
  have diff := A.one_le_mass (sub_mem (me i) (me j)) (sub_ne_zero.mpr ne)
  have eq := A.two_energy hm hp hd dv ha hw e ij s
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have lt := mul_lt_mul_of_pos_left small (sub_pos.mpr pp)
  have root := hw.isOfFinOrder hp.ne_zero
  by_cases low : A.mass (a i) < 3/2 ∧ A.mass (a j) < 3/2
  · apply from_support root e (by rw [s]; exact card_le_two)
    intro l hl
    have mem : l ∈ supportOf a := mem_filter.mpr ⟨mem_univ _,hl⟩
    rw [s,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact A.torsion_of_mass_lt hm md (ha _) hl low.1
    · exact A.torsion_of_mass_lt hm md (ha _) hl low.2
  have b : 5/2 ≤ A.mass (a i)+A.mass (a j) := by
    push Not at low
    by_cases l : A.mass (a i) < 3/2
    · linarith [low l]
    · linarith
  have pe : p = 3 := by
    have pp' : (3:ℝ) ≤ p := by exact_mod_cast p3
    have ub : (p:ℝ) < 4 := by nlinarith [mul_le_mul_of_nonneg_left b (by linarith : (0:ℝ) ≤ p-2)]
    have : p < 4 := by exact_mod_cast ub
    omega
  rw [show (p:ℝ) = 3 by exact_mod_cast pe] at lt eq
  norm_num at lt eq
  have rd := A.torsion_of_mass_lt hm md (sub_mem (ha i) (ha j)) (sub_ne_zero.mpr ne)
    (by linarith)
  have use (l : Fin p) (hl : l ∈ supportOf a) (r : IsOfFinOrder (a l)) :
      Short 2 x := by
    rw [e,shift hp hw a (a l)]
    refine from_support root rfl ?_ ?_
    · have sub : supportOf (fun t => a t - a l) ⊆ univ.erase l := by
        intro t ht
        exact mem_erase.mpr ⟨fun h => (mem_filter.mp ht).2 (by simp [h]),mem_univ _⟩
      exact (card_le_card sub).trans (by simp [pe])
    intro t ht
    have minus (z : ℂ) (h : IsOfFinOrder z) : IsOfFinOrder (-z) := by
      rw [← neg_one_mul]
      exact IsOfFinOrder.mul (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩) h
    by_cases z : a t = 0
    · rw [z,zero_sub]
      exact minus _ r
    have mt : t ∈ supportOf a := mem_filter.mpr ⟨mem_univ _,z⟩
    rw [s,mem_insert,mem_singleton] at hl mt
    rcases hl with rfl|rfl <;> rcases mt with h|h <;> rw [h] at ht ⊢
    · exact (ht (sub_self _)).elim
    · simpa only [neg_sub] using minus _ rd
    · exact rd
    · exact (ht (sub_self _)).elim
  rcases lt_or_ge (A.mass (a i)) (3/2) with l|l
  · exact use i (by simp [s]) (A.torsion_of_mass_lt hm md (ha i) hi l)
  · exact use j (by simp [s]) (A.torsion_of_mass_lt hm md (ha j) hj (by linarith))


private theorem three_equal (hm : 0 < m) (hp : p.Prime) (hd : ¬p ∣ m) (dv : m*p ∣ N)
    (ha : ∀ i, a i ∈ R m) (hw : IsPrimitiveRoot w p) (e : x = eval w a)
    (c : (supportOf a).card = 3) (p5 : p = 5) (small : A.mass x < 2) : Short 2 x := by
  have md := (dvd_mul_right m p).trans dv
  have all (i) := ring_mono md (ha i)
  have cost := A.distance_formula hm hp hd dv ha hw e
  rw [c,show (p:ℝ) = 5 by exact_mod_cast p5] at cost
  norm_num at cost
  have lb : (3:ℝ) ≤ ∑ i ∈ supportOf a, A.mass (a i) := by
    simpa [c] using sum_le_sum (s := supportOf a) fun i hi =>
      A.one_le_mass (all i) (mem_filter.mp hi).2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (supportOf a).card by omega)
  have nz := (mem_filter.mp hi).2
  have same (j) (hj : j ∈ supportOf a) : a j = a i := by
    by_contra ne
    have high := A.energy_gap all hj hi ne
    rw [c] at high
    norm_num at high
    linarith
  have r : IsOfFinOrder (a i) := by
    apply A.torsion_of_mass_lt hm md (ha i) nz
    have en : 0 ≤ A.energy a := sum_nonneg fun _ _ => sum_nonneg fun _ _ => A.mass_nonneg _
    rw [sum_congr (s₁ := supportOf a) rfl (show ∀ j ∈ supportOf a, A.mass (a j) = A.mass (a i)
      from fun j hj => by rw [same j hj]),sum_const,nsmul_eq_mul,c] at cost
    norm_num at cost
    linarith
  rw [e,shift hp hw a (a i)]
  refine from_support (hw.isOfFinOrder hp.ne_zero) rfl ?_ ?_
  · rw [complement _ nz same,card_compl,Fintype.card_fin,c,p5]
  intro j ne
  have z : a j = 0 := by
    by_contra h
    exact ne (sub_eq_zero.mpr (same j (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [z,zero_sub,← neg_one_mul]
  exact IsOfFinOrder.mul (isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,by norm_num⟩) r


/-- Cassels's second gap. The length bound counts the empty sum as zero. -/
theorem two_roots (hn : 0 < n) (dv : n ∣ N) (hx : x ∈ R n)
    (small : A.mass x < 2) : Short 2 x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases nz : x = 0
    · exact ⟨Fin 0,inferInstance,fun _ => 1,by simp,fun i => Fin.elim0 i,by simp [nz]⟩
    by_cases one : n = 1
    · subst n
      have low : A.mass x < 3/2 := by
        obtain ⟨k,rfl,e⟩ := A.mass_one_conductor hx
        have b : k^2 < 2 := by exact_mod_cast (e.symm.trans_lt small)
        have b' : (k:ℝ)^2 ≤ 1 := by exact_mod_cast (by omega : k^2 ≤ 1)
        linarith
      exact ⟨Unit,inferInstance,fun _ => x,by simp,fun _ => A.torsion_of_mass_lt hn dv hx nz low,by simp⟩
    obtain ⟨p,hp,m,e⟩ := Nat.exists_prime_and_dvd one
    rw [Nat.mul_comm] at e
    subst n
    have hm := Nat.pos_of_mul_pos_right hn
    have md := (dvd_mul_right m p).trans dv
    have step {w : ℂ} {a : Fin p → ℂ} (ha : ∀ i, a i ∈ R m)
        (hw : IsOfFinOrder w) (eq : x = eval w a) (k : (supportOf a).card ≤ 1) :
        Short 2 x := by
      obtain ⟨i,_,h,me⟩ := A.single_mass eq nz k hw
      rw [h]
      exact (ih m (lt_mul_of_one_lt_right hm hp.one_lt) hm md (ha i) (me.trans_lt small)).scale hw.pow
    by_cases hd : p ∣ m
    · obtain ⟨E⟩ := A.expansion hm hp dv hx
      have le := E.card_le md
      rw [E.exact_of_dvd hd] at le
      have b : E.support.card < 2 := by exact_mod_cast le.trans_lt small
      exact step E.mem E.root E.eq (show E.support.card ≤ 1 by omega)
    obtain ⟨w,a,hw,ha,eq,l,r⟩ := A.center hm hp hd dv hx
    have root := hw.isOfFinOrder hp.ne_zero
    have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have lt := mul_lt_mul_of_pos_left small (sub_pos.mpr pp)
    have c := mul_le_mul_of_nonneg_left (A.count (fun i => ring_mono md (ha i)))
      (by positivity : (0:ℝ) ≤ p)
    have up : (supportOf a).card < 4 := by
      by_contra! b
      have t : (4:ℝ) ≤ (supportOf a).card := by exact_mod_cast b
      linarith [mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ p)]
    by_cases k : (supportOf a).card ≤ 1
    · exact step ha root eq k
    by_cases three : (supportOf a).card = 3
    · rw [three] at c r
      norm_num at c r
      have l4 : 4 < p := by exact_mod_cast (by linarith : (4:ℝ) < p)
      have h7 : p < 7 := by exact_mod_cast (by linarith : (p:ℝ) < 7)
      have p5 : p = 5 := by
        interval_cases p
        · rfl
        · contradiction
      exact A.three_equal hm hp hd dv ha hw eq three p5 small
    have two : (supportOf a).card = 2 := by omega
    rw [two] at c
    norm_num at c
    have p3 : 3 ≤ p := by exact_mod_cast (by linarith : (2:ℝ) < p)
    obtain ⟨i,j,ij,s⟩ := card_eq_two.mp two
    by_cases same : a i = a j
    swap
    · exact A.two_different hm hp hd dv ha hw eq ij s same p3 small
    have same' (t) (ht : t ∈ supportOf a) : a t = a j := by
      rw [s,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact same
      · rfl
    have ne := (mem_filter.mp (show j ∈ supportOf a by simp [s])).2
    by_cases psmall : p = 3
    · apply step (a := fun t => a t - a j) (fun t => sub_mem (ha t) (ha j)) root
        (eq.trans (shift hp hw _ _))
      rw [complement _ ne same',card_compl,Fintype.card_fin,two,psmall]
    have cost := A.two_energy hm hp hd dv ha hw eq ij s
    rw [same,sub_self,show A.mass 0 = 0 by simp [mass]] at cost
    have large : (4:ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
    have unit : IsOfFinOrder (a j) := by
      apply A.torsion_of_mass_lt hm md (ha j) ne
      by_contra! high
      nlinarith [mul_nonneg (show (0:ℝ) ≤ p-2 by linarith) (sub_nonneg.mpr high)]
    exact from_support root eq two.le fun t ht => (same' t (mem_filter.mpr ⟨mem_univ _,ht⟩)).symm ▸ unit

end Sample

end CatLib.CyclotomicMean
