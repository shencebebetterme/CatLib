/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:46:48 +08:00
-/
module

public import CatLib.FusionRing.BasedRingTrace
public import CatLib.FusionRing.Dimension.PositiveModulePerron
public import CatLib.FusionRing.FusionSupport
public import CatLib.FusionRing.PositiveBasisModules

/-! # Positive modules over a finite-rank based ring

The additional lemma in the correction to EGNO, Exercise 3.4.3(i), does not
assume that the module itself is based. We use the averaging identity behind
Proposition 3.1.8 in place of a Perron projection. For a coordinate projection
`P` onto a stable subset, every commutator `P b - b P` with a basis action is
entrywise nonnegative. Its average against dual basis elements vanishes.
This forces the complement to be stable, even when the unit is not simple.
-/

@[expose] public section
noncomputable section

namespace CatLib

open Finset
open scoped Classical

variable {ι A κ M : Type*} [Ring A] [AddCommGroup M] [Module A M]

namespace BasedRingData

variable (B : BasedRingData ι A) [Fintype ι]

/-- The averaging identity with values in another ring. The basis action can be
any ring representation. The operator `T` need not be in its image. -/
theorem average_mul_swap {R : Type*} [Ring R] (ρ : A →+* R) (T : R) (a : A) :
    ∑ i, ρ (B.basis i) * (T * ρ a) * ρ (B.basis (B.dual i)) =
    ∑ i, ρ (B.basis i) * (ρ a * T) * ρ (B.basis (B.dual i)) := by
  let F (x y : A) := ρ x * T * ρ y
  have left (m : ι) :
      ∑ i, F (B.basis i) (B.basis m * B.basis (B.dual i)) =
      ∑ i, F (B.basis i * B.basis m) (B.basis (B.dual i)) := by
    calc
      _ = ∑ i, ∑ j, B.coeff m (B.dual i) (B.dual j) • F (B.basis i) (B.basis (B.dual j)) := by
        apply sum_congr rfl
        intro i _
        rw [← B.sum_coeff_smul m (B.dual i)]
        simp only [F, map_sum, map_zsmul, mul_sum, mul_smul_comm]
        exact (Equiv.sum_comp B.dual (fun j =>
          B.coeff m (B.dual i) j • (ρ (B.basis i) * T * ρ (B.basis j)))).symm
      _ = ∑ j, ∑ i, B.coeff j m i • F (B.basis i) (B.basis (B.dual j)) := by
        rw [sum_comm]
        simp only [B.coeff_rotate m, B.dual_involutive _]
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [← B.sum_coeff_smul i m]
        simp only [F, map_sum, map_zsmul, sum_mul, smul_mul_assoc]
  conv => lhs; rw [← B.basis.sum_repr a, map_sum]
  conv => rhs; rw [← B.basis.sum_repr a, map_sum]
  simp only [map_zsmul, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [sum_comm, sum_comm (f := fun i j =>
    B.basis.repr a j • (ρ (B.basis i) * (ρ (B.basis j) * T) * ρ (B.basis (B.dual i))))]
  apply sum_congr rfl
  intro m _
  simp only [← Finset.smul_sum]
  simpa [F, mul_assoc] using congrArg (fun z : R => B.basis.repr a m • z) (left m)

private theorem local_unit {e b : ι} (he : B.basis.repr 1 e ≠ 0)
    (L : A →ₗ[ℤ] A) (hl : L 1 = B.basis b)
    (pos : ∀ i k, 0 ≤ B.basis.repr (L (B.basis i)) k)
    (ne : L (B.basis e) ≠ 0) : L (B.basis e) = B.basis b := by
  have bound (k : ι) : B.basis.repr (L (B.basis e)) k ≤ B.basis.repr (B.basis b) k := by
    have h := single_le_sum (f := fun i => B.basis.repr 1 i * B.basis.repr (L (B.basis i)) k)
      (fun i _ => mul_nonneg (B.one_nonneg i) (pos i k)) (mem_univ e)
    rw [B.unit_coeff_eq_one e he, one_mul] at h
    refine h.trans_eq ?_
    have eq := congrArg ((B.basis.coord k).comp L) (B.basis.sum_repr 1)
    simpa only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply, Module.Basis.coord_apply, hl]
      using eq
  have off (k : ι) (hk : k ≠ b) : B.basis.repr (L (B.basis e)) k = 0 := by
    apply le_antisymm _ (pos e k)
    simpa [Finsupp.single_apply, Ne.symm hk] using bound k
  have diag : B.basis.repr (L (B.basis e)) b ≠ 0 := by
    intro h
    apply ne
    apply B.basis.repr.injective
    ext k
    by_cases hk : k = b
    · simp [hk, h]
    · simp [off k hk]
  apply B.basis.repr.injective
  ext k
  by_cases hk : k = b
  · subst k
    have h := bound b
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same] at h ⊢
    have := pos e b
    omega
  · simp [off k hk, Ne.symm hk]

end BasedRingData

namespace PositiveModuleBasis

variable {B : BasedRingData ι A} (N : PositiveModuleBasis B.toPositiveBasis κ M)

private abbrev act : A →+* Module.End ℤ M := Module.toModuleEnd ℤ M

private def entry (T : Module.End ℤ M) (j k : κ) : ℤ := N.basis.repr (T (N.basis j)) k

private def Nonneg (T : Module.End ℤ M) : Prop := ∀ j k, 0 ≤ N.entry T j k

private theorem nonneg_act (i : ι) : N.Nonneg (act (B.basis i)) := N.smul_nonneg i

private theorem entry_mul (S T : Module.End ℤ M) (j k : κ) :
    N.entry (S * T) j k =
      ∑ t ∈ (N.basis.repr (T (N.basis j))).support, N.entry T j t * N.entry S t k := by
  have h := congrArg ((N.basis.coord k).comp S) (N.basis.linearCombination_repr (T (N.basis j)))
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul,
    LinearMap.comp_apply, Module.Basis.coord_apply, entry, Module.End.mul_apply] using h.symm

private theorem Nonneg.mul {S T : Module.End ℤ M} (hs : N.Nonneg S) (ht : N.Nonneg T) :
    N.Nonneg (S * T) := by
  intro j k
  rw [N.entry_mul]
  exact sum_nonneg fun t _ => mul_nonneg (ht j t) (hs t k)

private theorem entry_mul_pos {S T : Module.End ℤ M} (hs : N.Nonneg S) (ht : N.Nonneg T)
    {j t k : κ} (hjt : 0 < N.entry T j t) (htk : 0 < N.entry S t k) :
    0 < N.entry (S * T) j k := by
  rw [N.entry_mul]
  exact sum_pos' (fun l _ => mul_nonneg (ht j l) (hs l k))
    ⟨t, Finsupp.mem_support_iff.mpr hjt.ne', mul_pos hjt htk⟩

private theorem Nonneg.add {S T : Module.End ℤ M} (hs : N.Nonneg S) (ht : N.Nonneg T) :
    N.Nonneg (S + T) := by
  intro j k
  simpa only [entry, LinearMap.add_apply, map_add, Finsupp.add_apply] using add_nonneg (hs j k) (ht j k)

private def proj (s : Set κ) : Module.End ℤ M :=
  N.basis.constr ℤ fun j => if j ∈ s then N.basis j else 0

private theorem proj_coord (s : Set κ) (k : κ) (x : M) :
    N.basis.repr (N.proj s x) k = if k ∈ s then N.basis.repr x k else 0 := by
  have eq : (N.basis.coord k).comp (N.proj s) = if k ∈ s then N.basis.coord k else 0 := by
    apply N.basis.ext
    intro j
    by_cases h : j = k
    · subst j
      split <;> simp_all [proj]
    · split <;> by_cases hj : j ∈ s <;> simp [proj, hj, h]
  split at eq <;> split <;> first | exact DFunLike.congr_fun eq x | contradiction

private def cross (s : Set κ) (T : Module.End ℤ M) : Module.End ℤ M :=
  N.proj s * T - T * N.proj s

private theorem entry_cross (s : Set κ) (T : Module.End ℤ M) (j k : κ) :
    N.entry (N.cross s T) j k =
      (if k ∈ s then N.entry T j k else 0) - (if j ∈ s then N.entry T j k else 0) := by
  simp only [entry, cross, LinearMap.sub_apply, Module.End.mul_apply, map_sub, Finsupp.sub_apply,
    proj_coord]
  by_cases h : j ∈ s <;> simp [proj, h]

private theorem nonneg_cross {s : Set κ} (hs : N.IsStable s) (i : ι) :
    N.Nonneg (N.cross s (act (B.basis i))) := by
  intro j k
  rw [N.entry_cross]
  split_ifs with hk hj hj
  · simp
  · simpa using N.nonneg_act i j k
  · have h : N.entry (act (B.basis i)) j k = 0 := by
      by_contra h
      exact hk (hs i j hj k h)
    rw [h]
    simp
  · simp

variable [Fintype ι]

/-- Averaging any commutator with a ring action gives zero. If the commutator
is entrywise nonnegative, all the summands already vanish separately. -/
private theorem cross_zero (s : Set κ) (a : A) (h : N.Nonneg (N.cross s (act a)))
    (i : ι) (j k : κ) :
    N.entry (act (B.basis i) * N.cross s (act a) * act (B.basis (B.dual i))) j k = 0 := by
  let F (t : ι) := act (B.basis t) * N.cross s (act a) * act (B.basis (B.dual t))
  have hz : ∑ t, F t = 0 := by
    simp only [F, cross, mul_sub, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (B.average_mul_swap act (N.proj s) a)
  have total : ∑ t, N.entry (F t) j k = 0 := by
    have eq := congrArg (fun T : Module.End ℤ M => N.basis.repr (T (N.basis j)) k) hz
    simpa only [entry, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, LinearMap.zero_apply,
      map_zero, Finsupp.zero_apply] using eq
  have pos (t : ι) : N.Nonneg (F t) :=
    Nonneg.mul N (Nonneg.mul N (N.nonneg_act t) h) (N.nonneg_act _)
  exact (sum_eq_zero_iff_of_nonneg fun t _ => pos t j k).mp total i (mem_univ _)

private theorem entry_expand (a : A) (j k : κ) :
    ∑ i, B.basis.repr a i * N.entry (act (B.basis i)) j k = N.entry (act a) j k := by
  let f := (act (A := A) (M := M)).toAddMonoidHom.toIntLinearMap
  let g : Module.End ℤ M →ₗ[ℤ] ℤ := (N.basis.coord k).comp (LinearMap.applyₗ (N.basis j))
  have eq := congrArg (g.comp f) (B.basis.sum_repr a)
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply] at eq
  exact eq

/-- A module label lies in the support of a unit summand. -/
private theorem local_unit (j : κ) : ∃ e : ι, B.basis.repr 1 e ≠ 0 ∧
    0 < N.entry (act (B.basis e)) j j := by
  by_contra! h
  have zero : N.entry (act (1 : A)) j j = 0 := by
    rw [← N.entry_expand]
    apply sum_eq_zero
    intro i _
    by_cases hi : B.basis.repr 1 i = 0
    · simp [hi]
    · rw [le_antisymm (h i hi) (N.nonneg_act i j j), mul_zero]
  simp [entry] at zero

omit [Fintype ι] in
private theorem mul_ne_zero {a b : ι} {j t k : κ}
    (h : 0 < N.entry (act (B.basis b)) j t) (h' : 0 < N.entry (act (B.basis a)) t k) :
    B.basis a * B.basis b ≠ 0 := by
  have pos := N.entry_mul_pos (N.nonneg_act a) (N.nonneg_act b) h h'
  intro zero
  rw [← map_mul, zero, map_zero] at pos
  simp [entry] at pos

/-- If `b` sends `j` to a sum containing `k`, then `b*` acts nontrivially on `k`.
There is no assertion about the coefficient of `j` in this action. -/
private theorem dual_action_nonzero {b : ι} {j k : κ}
    (h : 0 < N.entry (act (B.basis b)) j k) :
    ∃ t, 0 < N.entry (act (B.basis (B.dual b))) k t := by
  obtain ⟨f, hf, hk⟩ := N.local_unit k
  have eq := B.local_unit (b := b) hf (LinearMap.mulRight ℤ (B.basis b))
    (one_mul _) (fun i l => B.mul_nonneg i b l) (N.mul_ne_zero h hk)
  have occ : B.Occurs f b b := by
    change B.basis.repr ((LinearMap.mulRight ℤ (B.basis b)) (B.basis f)) b ≠ 0
    rw [eq]
    simp
  have pos := lt_of_le_of_ne (B.mul_nonneg b (B.dual b) f)
    (Ne.symm ((B.occurs_right_dual f b b).mp occ))
  have diag : 0 < N.entry (act (B.basis b * B.basis (B.dual b))) k k := by
    rw [← N.entry_expand]
    exact sum_pos' (fun t _ => mul_nonneg (B.mul_nonneg _ _ t) (N.nonneg_act _ k k))
      ⟨f, mem_univ _, mul_pos pos hk⟩
  by_contra! hzero
  rw [map_mul, N.entry_mul] at diag
  exact diag.ne' (sum_eq_zero fun t _ => by
    rw [le_antisymm (hzero t) (N.nonneg_act _ _ _), zero_mul])

/-- A stable subset in a positive module over a finite-rank based ring has a
stable complement. This requires no transpose identity for the module. -/
theorem stable_compl_of_finite_rank {s : Set κ} (hs : N.IsStable s) : N.IsStable sᶜ := by
  intro b j hj k h hk
  have edge := lt_of_le_of_ne (N.nonneg_act b j k) (Ne.symm h)
  obtain ⟨t, ht⟩ := N.dual_action_nonzero edge
  obtain ⟨e, he, ej⟩ := N.local_unit j
  have be : B.basis b * B.basis e = B.basis b :=
    B.local_unit he (LinearMap.mulLeft ℤ (B.basis b)) (mul_one _)
      (fun i l => B.mul_nonneg b i l) (N.mul_ne_zero ej edge)
  have dual : B.basis (B.dual e) * B.basis (B.dual b) = B.basis (B.dual b) := by
    simpa only [map_mul, MulOpposite.unop_mul, B.anti_basis] using
      congrArg (fun x => (B.anti x).unop) be
  -- The j,k entry crosses the cut. Follow it by a nonzero arrow out of k.
  let X : Module.End ℤ M := act (B.basis b)
  let Y : Module.End ℤ M := act (B.basis (B.dual b))
  let U : Module.End ℤ M := act (B.basis e)
  let V : Module.End ℤ M := act (B.basis (B.dual e))
  have vy : V * Y = Y := by
    unfold V Y
    rw [← map_mul, dual]
  have hj' : j ∉ s := hj
  have off : 0 < N.entry (N.cross s X) j k := by
    simp only [N.entry_cross, hk, hj', ↓reduceIte, sub_zero]
    exact edge
  have px : N.Nonneg (N.cross s X) := N.nonneg_cross hs b
  have py : N.Nonneg (N.cross s Y) := N.nonneg_cross hs _
  have first : 0 < N.entry (V * (Y * N.cross s X) * U) j t := by
    rw [← mul_assoc, vy]
    exact N.entry_mul_pos (Nonneg.mul N (N.nonneg_act _) px) (N.nonneg_act _) ej
      (N.entry_mul_pos (N.nonneg_act _) px off ht)
  have second : 0 ≤ N.entry (V * (N.cross s Y * X) * U) j t :=
    Nonneg.mul N (Nonneg.mul N (N.nonneg_act _) (Nonneg.mul N py (N.nonneg_act _)))
      (N.nonneg_act _) j t
  -- The two summands form the commutator with b* b, sandwiched by e* and e.
  have deriv : N.cross s (act (B.basis (B.dual b) * B.basis b)) =
      Y * N.cross s X + N.cross s Y * X := by
    rw [map_mul]
    unfold cross X Y
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  have pos : N.Nonneg (N.cross s (act (B.basis (B.dual b) * B.basis b))) := by
    rw [deriv]
    exact Nonneg.add N (Nonneg.mul N (N.nonneg_act _) px) (Nonneg.mul N py (N.nonneg_act _))
  have zero := N.cross_zero s _ pos (B.dual e) j t
  rw [deriv, B.dual_involutive, mul_add, add_mul] at zero
  have sum : N.entry (V * (Y * N.cross s X) * U) j t +
      N.entry (V * (N.cross s Y * X) * U) j t = 0 := by
    simpa only [entry, LinearMap.add_apply, map_add, Finsupp.add_apply] using zero
  exact (add_pos_of_pos_of_nonneg first second).ne' sum

omit [Fintype ι] in
/-- The extra lemma in the correction to EGNO 3.4.3(i). Over a finite-rank
based ring, every indecomposable positive module is irreducible of finite
rank, even if its action does not preserve duality. -/
theorem irreducible_and_finite_of_indecomposable [Finite ι] (hi : N.IsIndecomposable) :
    N.IsIrreducible ∧ Finite κ := by
  let := Fintype.ofFinite ι
  have irr : N.IsIrreducible := fun s hn hs => hi s hn hs (N.stable_compl_of_finite_rank hs)
  exact ⟨irr, N.finite_of_irreducible irr⟩

end PositiveModuleBasis

end CatLib
