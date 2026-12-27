/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:18:03 +08:00
-/
module

public import CatLib.Models.SlTwo.SU2
public import CatLib.Models.SlTwo.ADE.Matrix

/-! # A fixed vector of the E₆ recoupling matrix

On the five channels of the square of weight six at level ten, two
crossings are trivial. Subtract the complex conjugate hexagon from the
hexagon on these two channels. Their two rows, restricted to the other
three channels, are totally isotropic for a nonsingular diagonal form.
The two rows are therefore proportional on those three channels.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E6
open scoped ComplexConjugate
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

abbrev I := Weight 10
def F (x y : I) := (data 10).F 6 6 6 6 x y
def B (i : I) := crossing 10 6 i 6
def delta (i : I) := B i - conj (B i)

theorem allowed : ∀ i : I, (channels 10).allows 6 6 i ↔
    i=0 ∨ i=2 ∨ i=4 ∨ i=6 ∨ i=8 := by decide +kernel

theorem flip (i j : I) : F i j = F j i := (data 10).reflection _ _ _ _ _ _

theorem cap_ne (i : I) (h : (channels 10).allows 6 6 i) : F i 0 ≠ 0 :=
  racahF_cap_ne_zero 10 6 6 i h

private theorem real (i j : I) : conj (F i j) = F i j := racahF_real 10 6 6 6 6 i j

private theorem half : halfTwist 10 6 = -1 := by
  rw [halfTwist]
  refine Eq.trans ?_ Complex.exp_pi_mul_I
  congr 1
  norm_num

theorem crossing_six : crossing 10 6 6 6 = 1 := by
  rw [crossing,ite_eq_left (by decide),half]
  norm_num

theorem crossing_unit : crossing 10 6 6 0 = 1 := by
  rw [crossing,ite_eq_left (by decide),half,halfTwist_zero]
  norm_num

private theorem bfix {i : I} (h : i=0 ∨ i=6) : B i = 1 := by
  rcases h with rfl | rfl
  · exact (crossing_comm 10 6 0 6).trans (crossing_zero_left _ _)
  · exact crossing_six

private theorem delta_ne {i : I} (h : i=2 ∨ i=4 ∨ i=8) : delta i ≠ 0 := by
  have a : (channels 10).allows 6 i 6 := by rcases h with rfl|rfl|rfl <;> decide
  have n : twist 10 i ≠ twist 10 0 := by
    rw [Ne,Height.twist_eq_iff]
    rcases h with rfl|rfl|rfl <;> decide
  intro eq
  have e : B i = conj (B i) := sub_eq_zero.mp eq
  have t : B i * B i = 1 := by
    conv_lhs => rhs; rw [e]
    rw [Complex.mul_conj', B,norm_crossing 10 _ _ _ a]
    norm_num
  unfold B at t
  have c := crossing_balancing 10 6 i 6 a
  rw [crossing_comm 10 i 6,mul_assoc,t,mul_one] at c
  exact n ((mul_left_cancel₀ (Complex.exp_ne_zero _) (c.symm.trans (mul_one _).symm)).trans
    (twist_zero _).symm)

private theorem outside (i : I) (h : ¬ (channels 10).allows 6 6 i) (j : I) :
    F i j = 0 := by
  by_contra n
  have s := (data 10).supported 6 6 6 6 i j n
  simp [h] at s

private theorem entry (i : I) (hi : i=0 ∨ i=6) (j : I) (hj : j=0 ∨ j=6) :
    ∑ l, F i l * B l * F j l = F i j := by
  have e {a : I} (h : a=0 ∨ a=6) : crossing 10 6 6 a = 1 := by
    rcases h with rfl|rfl
    · exact crossing_unit
    · exact crossing_six
  have p := (data 10).hexagon 6 6 6 6 i j
  rw [e hi,e hj,one_mul,mul_one] at p
  refine Eq.trans ?_ p
  exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (flip j l)

private theorem isotropic {i j : I} (a : i=0 ∨ i=6) (b : j=0 ∨ j=6) :
    delta 2 * F 2 i * F 2 j + delta 4 * F 4 i * F 4 j + delta 8 * F 8 i * F 8 j = 0 := by
  have e := entry i a j b
  have w := congrArg (fun z => conj z) e
  simp only [map_sum,map_mul,real] at w
  have t : ∑ l, delta l * F l i * F l j = 0 := by
    rw [← sub_self (F i j)]
    refine Eq.trans ?_ (congrArg₂ (· - ·) e w)
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [flip i l,flip j l,delta]
    ring
  rw [← Finset.sum_subset (Finset.subset_univ ({2,4,8} : Finset I))] at t
  · rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
      ← add_assoc] at t
    exact t
  · intro l _ hl
    by_cases al : (channels 10).allows 6 6 l
    · have u : l=0 ∨ l=6 := by
        rw [allowed] at al
        simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        tauto
      simp [delta,bfix u]
    · rw [outside l al,mul_zero,zero_mul]

private theorem minor {u v w a b c x y z : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (xx : u*a*a+v*b*b+w*c*c=0) (xy : u*a*x+v*b*y+w*c*z=0)
    (yy : u*x*x+v*y*y+w*z*z=0) : a*y=b*x := by
  have hz : u*v*(a*y-b*x)^2 = 0 := by
    calc
      _ = (u*a*a+v*b*b)*(u*x*x+v*y*y)-(u*a*x+v*b*y)^2 := by ring
      _ = 0 := by
        rw [eq_neg_of_add_eq_zero_left xx,eq_neg_of_add_eq_zero_left xy,eq_neg_of_add_eq_zero_left yy]
        ring
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hu hv)))

/-- The coefficient of the vacuum channel relative to the weight-six channel. -/
def scale : ℂ := -F 2 6 / F 2 0

theorem off_diagonal (i : I) (h : ¬ (i=0 ∨ i=6)) : scale * F i 0 + F i 6 = 0 := by
  by_cases m : (channels 10).allows 6 6 i
  · have a := isotropic (i:=0) (j:=0) (.inl rfl) (.inl rfl)
    have b := isotropic (i:=0) (j:=6) (.inl rfl) (.inr rfl)
    have c := isotropic (i:=6) (j:=6) (.inr rfl) (.inr rfl)
    have det : F 2 0 * F i 6 = F i 0 * F 2 6 := by
      rcases (allowed _).mp m with rfl|rfl|rfl|rfl|rfl
      · exact (h (.inl rfl)).elim
      · rfl
      · exact minor (delta_ne (.inl rfl)) (delta_ne (.inr (.inl rfl))) a b c
      · exact (h (.inr rfl)).elim
      · rw [add_right_comm] at a b c
        exact minor (delta_ne (.inl rfl)) (delta_ne (.inr (.inr rfl))) a b c
    rw [scale]
    field_simp [cap_ne 2 (by decide)]
    linear_combination det
  · simp only [outside i m,mul_zero,zero_add]

/-- The vector supported on the two trivial crossing phases is fixed by
recoupling. On that vector the hexagon reduces to row orthogonality. -/
theorem fixed (i : I) :
    scale * F i 0 + F i 6 = (if i=0 then scale else 0) + (if i=6 then 1 else 0) := by
  by_cases h : i=0 ∨ i=6
  · have b (j : I) : ∑ l, F i l * F j l = if i=j then 1 else 0 := by
      have a : ((channels 10).allows 6 6 i && (channels 10).allows i 6 6) = true := by
        rcases h with rfl|rfl <;> decide
      simpa only [F,a,and_true] using (data 10).rows 6 6 6 6 i j
    calc
      _ = scale * ∑ l, F i l * F 0 l + ∑ l, F i l * F 6 l := by
        rw [← entry i h 0 (.inl rfl),← entry i h 6 (.inr rfl),
          Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        by_cases u : l=0 ∨ l=6
        · rw [bfix u,mul_one]
        · rw [flip 0 l,flip 6 l]
          linear_combination (F i l * B l - F i l) * off_diagonal l u
      _ = _ := by rw [b,b]; simp [mul_ite]
  · rw [off_diagonal i h,ite_eq_right (fun e => h (.inl e)),ite_eq_right (fun e => h (.inr e)),add_zero]

theorem scale_ne : scale ≠ 0 := by
  intro z
  have e := fixed 0
  simp [z] at e
  exact cap_ne 6 (by decide) ((flip 6 0).trans e)

/-- The tree with output the unit has a single intermediate channel.
The scalar hexagon determines its recoupling sign. -/
theorem scalar (i : I) :
    (data 10).F 6 6 6 0 i 6 = if i=6 then 1 else 0 := by
  by_cases h : i=6
  · subst i
    have off (l : I) (hl : l ≠ 6) : (data 10).F 6 6 6 0 6 l = 0 := by
      by_contra ne
      have z := (data 10).supported 6 6 6 0 6 l ne
      simp only [Bool.and_eq_true,allows_vacuum] at z
      exact hl z.2.symm
    have row := (data 10).rows 6 6 6 0 6 6
    have hex := (data 10).hexagon 6 6 6 0 6 6
    rw [Finset.sum_eq_single_of_mem 6 (Finset.mem_univ _) (by intro l _ hl; rw [off l hl,zero_mul]),
      ite_eq_left (by decide)] at row
    rw [Finset.sum_eq_single_of_mem 6 (Finset.mem_univ _) (by intro l _ hl; rw [off l hl,zero_mul,zero_mul]),
      crossing_unit,mul_one,row,crossing_six,one_mul,mul_one] at hex
    exact hex.symm.trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra ne
    have z := (data 10).supported 6 6 6 0 i 6 ne
    simp only [Bool.and_eq_true,allows_vacuum] at z
    exact h z.1.1.2

end CatLib.SlTwo.SU2.E6
