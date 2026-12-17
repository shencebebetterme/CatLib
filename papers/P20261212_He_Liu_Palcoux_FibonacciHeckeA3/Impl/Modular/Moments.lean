/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Spectrum

/-! # The last two twist-one columns by quadratic moments

Let `d = 15 / √5 • (S₉ - S₁₀)` and `v = 15 / √5 • (S₀ - S₁)`.
The six groups of labels are the trivial, two fifth-root, third-root,
fifteenth-root and fourth-root groups, in that order. Averaging the
twisted inner products of `d` with `d` and `v` gives two linear equations
for each family of contributions. Together with orthogonality they
force equality in sums of squares on all nontrivial groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
namespace Modular.Moments

abbrev Vec := Label → ℝ
def part (b : Label → Fin 6) (f : Vec) (k : Fin 6) :=
  ∑ i ∈ Finset.univ.filter (fun i => b i = k), f i

/-- The three moments of a real vector. -/
structure Test (b : Label → Fin 6) (f : Vec) (total first last : ℝ) : Prop where
  root : part b f 0 = first
  all : part b f 0 + part b f 1 + part b f 2 + part b f 3 + part b f 4 + part b f 5 = total
  avg : 8 * part b f 0 - 2 * part b f 1 - 2 * part b f 2 - 4 * part b f 3 + part b f 4 = 0
  chi : 2 * part b f 1 - 2 * part b f 2 - part b f 4 = last

variable {b : Label → Fin 6} {d v : Vec}

theorem part_nonneg (b : Label → Fin 6) (d : Vec) (k : Fin 6) :
    0 ≤ part b (d*d) k :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)

theorem expand (b : Label → Fin 6) (d v : Vec) (k : Fin 6) (x y : ℝ) :
    part b ((x • d + y • v)*(x • d + y • v)) k =
      x^2 * part b (d*d) k + 2*x*y * part b (d*v) k + y^2 * part b (v*v) k := by
  unfold part
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem zero {k : Fin 6} (eq : part b (d*d) k = 0) (i : Label) (hi : b i = k) : d i = 0 :=
  mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (d j))).mp eq i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))

theorem chamber {a : ℝ} (dims : ∀ k, part b (v*v) k = ![10,4,36,8,32,0] k)
    (even : ∃ z : ℤ, a = 2 * z)
    (D : Test b (d*d) 90 (2+2*a^2) (48*a))
    (E : Test b (d*v) 0 (4-2*a) (-48)) :
    a = -2 ∧ ∀ i, b i ≠ 0 → d i = if b i = 2 then v i else -v i := by
  obtain ⟨A,H,T,P⟩ := D
  obtain ⟨a₀,h,t,p⟩ := E
  have b1 := part_nonneg b d 1
  have b2 := part_nonneg b d 2
  have b3 := part_nonneg b d 3
  have b4 := part_nonneg b d 4
  have b5 := part_nonneg b d 5
  have c := dims 2
  have g := dims 3
  change part b (v*v) 2 = 36 at c
  change part b (v*v) 3 = 8 at g
  have z5 : part b (v*v) 5 = 0 := dims 5
  have cross_zero : part b (d*v) 5 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Pi.mul_apply,zero z5 i (Finset.mem_filter.mp hi).2,mul_zero]
  have val : a = -2 := by
    obtain ⟨z,hz⟩ := even
    have lower : -2 < (z:ℝ) := by nlinarith [sq_nonneg (a+4)]
    have upper : (z:ℝ) < 2 := by nlinarith [sq_nonneg (a-4)]
    have lo : -2 < z := by exact_mod_cast lower
    have hi : z < 2 := by exact_mod_cast upper
    have p2 := part_nonneg b ((3:ℝ) • d + (-1:ℝ) • v) 2
    have p3 := part_nonneg b ((3:ℝ) • d + (-1:ℝ) • v) 3
    rw [expand] at p2 p3
    interval_cases z <;> norm_num at hz
    · linarith
    · rw [hz] at A P a₀
      linarith
    · rw [hz] at A P
      linarith
  refine ⟨val,?_⟩
  rw [val] at A P a₀
  have v1 : part b (v*v) 1 = 4 := dims 1
  have v4 : part b (v*v) 4 = 32 := dims 4
  let f := (1:ℝ) • d + (1:ℝ) • v
  have p1 := part_nonneg b f 1
  have p3 := part_nonneg b f 3
  have eq (k) := expand b d v k 1 1
  change ∀ k, part b (f*f) k = _ at eq
  have z3 : part b (f*f) 3 = 0 := by linarith [eq 1,eq 3]
  have z1 : part b (f*f) 1 = 0 := by linarith [eq 1,eq 3]
  have z4 : part b (f*f) 4 = 0 := by linarith [eq 1,eq 3,eq 4]
  have z : part b (d*d) 5 = 0 := by linarith [eq 1,eq 3]
  have plus (k) (h : part b (f*f) k = 0) (i) (hi : b i = k) : d i = -v i := by
    have e := zero h i hi
    simpa [f,eq_neg_iff_add_eq_zero] using e
  have m3 : part b (d*v) 3 = -8 := by
    rw [← g,part,part,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Pi.mul_apply,plus 3 z3 i (Finset.mem_filter.mp hi).2,neg_mul]
  have z2 : part b (((1:ℝ) • d + (-1:ℝ) • v)*((1:ℝ) • d + (-1:ℝ) • v)) 2 = 0 := by
    rw [expand]
    linarith [eq 3]
  intro i hi
  by_cases q : b i = 2
  · simpa [q,sub_eq_add_neg] using sub_eq_zero.mp
      (by simpa [sub_eq_add_neg] using zero z2 i q : d i - v i = 0)
  rw [ite_eq_right q]
  have opt : b i = 1 ∨ b i = 3 ∨ b i = 4 ∨ b i = 5 := by omega
  rcases opt with u|u|u|u
  · exact plus _ z1 i u
  · exact plus _ z3 i u
  · exact plus _ z4 i u
  · rw [zero z i u,zero z5 i u,neg_zero]

end Modular.Moments
end CatLib.MoritaClassification
