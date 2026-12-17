/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:02:24 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeWord
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Dominant sums of two minuscule weights

For a dominant label in the weight set of a tensor product of two
minuscule representations, sum over all pairs with that label. Along
each raising step in the first factor the coefficients differ by
`-qᵢ`. This cancels the two terms of the coproduct on every zero
coordinate of the target. The construction works at specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Lusztig TensorProduct Module
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

variable {k ι Ω Γ : Type} [Field k] (D : Datum k ι) (o : MinusculeOrbit D.A Ω)
  (p : MinusculeOrbit D.A Γ)

namespace Pair

section Coefficients
variable [Fintype ι] [DecidableEq ι]

/-- Signed torus character on the root lattice in simple-root coordinates. -/
def scalar (z : ι → ℤ) : k := ∏ i, (-(D.param i : k)) ^ z i

theorem scalar_step (z : ι → ℤ) (i : ι) :
    scalar D (z + Pi.single i 1) = -(D.param i : k) * scalar D z := by
  rw [scalar, scalar]
  have h (j : ι) : -(D.param j : k) ≠ 0 := neg_ne_zero.mpr (Units.ne_zero _)
  simp only [Pi.add_apply, zpow_add₀ (h _), Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj]

/-- Coefficients on the root-lattice coset of a chosen orbit point.
The Cartan matrix need only be nonsingular over the rationals. -/
theorem coefficients (hA : D.A.det ≠ 0) (a : Ω) :
    ∃ c : Ω → k, c a = 1 ∧ ∀ i x, o.label x i = -1 →
      c (o.reflect i x) = -(D.param i : k) * c x := by
  let R := D.A.mulVec
  have inj : Function.Injective R := Matrix.mulVec_injective_of_det_ne_zero hA
  let v := fun x => o.label x - o.label a
  let c := fun x => if h : ∃ z, R z = v x then scalar D h.choose else 0
  have hc (x : Ω) (z : ι → ℤ) (hz : R z = v x) : c x = scalar D z := by
    have h : ∃ z, R z = v x := ⟨z,hz⟩
    rw [show c x = scalar D h.choose from dite_eq_left h, inj (h.choose_spec.trans hz.symm)]
  refine ⟨c, ?_, ?_⟩
  · rw [hc a 0 (by simp [R, v])]
    simp [scalar]
  intro i x hx
  have e : v (o.reflect i x) = v x + R (Pi.single i 1) := by
    dsimp [R,v]
    rw [Matrix.mulVec_single_one]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.col_apply, o.coord, hx, neg_one_mul]
    abel
  by_cases h : ∃ z, R z = v x
  · obtain ⟨z,hz⟩ := h
    rw [hc x z hz, hc _ (z + Pi.single i 1) (by
      rw [e, ← hz]; exact Matrix.mulVec_add _ _ _), scalar_step]
  · have h' : ¬∃ z, R z = v (o.reflect i x) := by
      rintro ⟨z,hz⟩
      apply h
      refine ⟨z - Pi.single i 1, ?_⟩
      change D.A.mulVec _ = _
      rw [Matrix.mulVec_sub]
      exact sub_eq_of_eq_add (hz.trans e)
    simp only [c, dite_eq_right h, dite_eq_right h', mul_zero]

end Coefficients

/-- The pairs of orbit points with a prescribed sum. -/
abbrev Fibre (μ : ι → ℕ) :=
  {z : Ω × Γ // o.label z.1 + p.label z.2 = fun i => (μ i : ℤ)}

variable (μ : ι → ℕ) (i : ι)

theorem value (z : Fibre D o p μ) :
    o.label z.val.1 i + p.label z.val.2 i = (μ i : ℤ) :=
  congrFun z.property i

/-- Simultaneous reflection fixes the sum at a zero coordinate. -/
def flip (hi : μ i = 0) : Equiv.Perm (Fibre D o p μ) :=
  let f := fun z : Fibre D o p μ =>
    (⟨(o.reflect i z.val.1, p.reflect i z.val.2), by
      funext j
      change o.label (o.reflect i z.val.1) j + p.label (p.reflect i z.val.2) j = _
      rw [o.coord, p.coord, sub_add_sub_comm, ← add_mul, value D o p μ i z, hi,
        Nat.cast_zero, zero_mul, sub_zero, value D o p μ j z]⟩ : Fibre D o p μ)
  have e : Function.Involutive f := by
    intro z
    apply Subtype.ext
    exact Prod.ext (o.reflect_twice D i _) (p.reflect_twice D i _)
  ⟨f,f,e,e⟩

variable [CharZero k] [Fintype Ω] [DecidableEq Ω] [Fintype Γ] [DecidableEq Γ]

/-- The tensor product in which the highest vector lives. -/
def modulePair : WeightModule D :=
  WeightModule.tensor (o.letterModule D) (p.letterModule D)

local notation "M" => modulePair D o p

def term (c : Ω → k) (z : Fibre D o p μ) : (M).obj.V :=
  c z.val.1 • (M).p.basis z.val

def vector (c : Ω → k) : (M).obj.V := ∑ z, term D o p μ c z

theorem degree (z : Fibre D o p μ) : (M).p.degree z.val = fun j => (μ j : ℤ) := z.property

theorem nonzero (c : Ω → k) (z : Fibre D o p μ) (hc : c z.val.1 = 1) :
    vector D o p μ c ≠ 0 := by
  intro h
  have e := congrArg (fun x => (M).p.basis.repr x z.val) h
  simp only [vector, term, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
    Basis.repr_self, Finsupp.single_apply, map_zero, Finsupp.zero_apply] at e
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)] at e
  · simp [hc] at e
  · intro w _ hw
    rw [ite_eq_right (mt Subtype.ext hw), smul_zero]

theorem projected (c : Ω → k) :
    (M).p.proj (fun j => (μ j : ℤ)) (vector D o p μ c) = vector D o p μ c := by
  simp only [vector, term, map_sum, map_smul, WeightBasis.proj_basis, degree, ite_true]

theorem toral (c : Ω → k) :
    HasWeight D (M).obj (fun j => (μ j : ℤ)) (vector D o p μ c) := by
  intro j
  rw [vector, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [term, map_smul, (M).p.toral z.val j, degree, smul_comm]

omit [CharZero k] in
private theorem kills (s : Half) (j : ι) (x : Ω) :
    ∀ m > (if o.label x j = source s then 1 else 0 : ℕ),
      (o.representation D).ρ (dp D s j m) (o.basis D x) = 0 := by
  intro m hm
  match m with
  | 0 => omega
  | 1 => rw [dp_one_basis, ite_eq_right (by split_ifs at hm <;> omega)]
  | _ + 2 => rw [dp_higher, LinearMap.zero_apply]

theorem kill_term (c : Ω → k) (s : Half) (m : ℕ) (z : Fibre D o p μ)
    (hm : (if o.label z.val.1 i = source s then 1 else 0) +
      (if p.label z.val.2 i = source s then 1 else 0) < m) :
    (M).obj.ρ (dp D s i m) (term D o p μ c z) = 0 := by
  rw [term, map_smul]
  refine Eq.trans (congrArg (c z.val.1 • ·) ?_) (smul_zero _)
  change (FiniteModuleRep.tensor (o.representation D) (p.representation D)).ρ _
    (((o.basis D).tensorProduct (p.basis D)) (z.val.1,z.val.2)) = 0
  rw [Basis.tensorProduct_apply]
  exact kills_tensor D s i (kills D o s i _) (kills D p s i _) hm

private theorem step (c : Ω → k) (s : Half) (z : Fibre D o p μ) :
    (M).obj.ρ (dp D s i 1) (term D o p μ c z) =
      c z.val.1 • (weight (D.param i) (leftExp s (p.label z.val.2 i)) •
        ((if o.label z.val.1 i = source s then o.basis D (o.reflect i z.val.1) else 0)
          ⊗ₜ[k] p.basis D z.val.2) +
      weight (D.param i) (rightExp s (o.label z.val.1 i)) •
        (o.basis D z.val.1 ⊗ₜ[k]
          (if p.label z.val.2 i = source s then p.basis D (p.reflect i z.val.2) else 0))) := by
  rw [term, map_smul]
  change (c z.val.1 • (FiniteModuleRep.tensor (o.representation D) (p.representation D)).ρ _
    (((o.basis D).tensorProduct (p.basis D)) (z.val.1,z.val.2))) = _
  rw [Basis.tensorProduct_apply, step_tensor D s i (o.toral_basis D _) (p.toral_basis D _),
    dp_one_basis, dp_one_basis]

variable (c : Ω → k) (hc : ∀ j x, o.label x j = -1 →
  c (o.reflect j x) = -(D.param j : k) * c x)
include hc

private theorem cancel_neg (hi : μ i = 0) (s : Half) (z : Fibre D o p μ)
    (hz : o.label z.val.1 i = -1) :
    (M).obj.ρ (dp D s i 1) (term D o p μ c z) +
      (M).obj.ρ (dp D s i 1) (term D o p μ c (flip D o p μ i hi z)) = 0 := by
  have hy : p.label z.val.2 i = 1 := by have := value D o p μ i z; omega
  rw [step, step]
  cases s <;>
    simp [flip, source, leftExp, rightExp, coord_self, reflect_twice, hz, hy, hc i _ hz,
      weight_eq, smul_smul, mul_comm]

/-- At zero coordinates, simultaneous reflection pairs terms with opposite images
for both raising and lowering. -/
theorem cancel (hi : μ i = 0) (s : Half) (z : Fibre D o p μ) :
    (M).obj.ρ (dp D s i 1) (term D o p μ c z) +
      (M).obj.ρ (dp D s i 1) (term D o p μ c (flip D o p μ i hi z)) = 0 := by
  have hz := o.bound z.val.1 i
  rcases (show o.label z.val.1 i = -1 ∨ o.label z.val.1 i = 0 ∨ o.label z.val.1 i = 1
    by omega) with h|h|h
  · exact cancel_neg D o p μ i c hc hi s z h
  · have hy : p.label z.val.2 i = 0 := by have := value D o p μ i z; omega
    rw [kill_term, kill_term, add_zero] <;> cases s <;> simp [flip, source, coord_self, h, hy]
  · let e := flip D o p μ i hi
    have h' : o.label (e z).val.1 i = -1 := (o.coord_self D i _).trans (congrArg Neg.neg h)
    have hz' : e (e z) = z := e.symm_apply_apply z
    have g := cancel_neg D o p μ i c hc hi s (e z) h'
    rw [hz'] at g
    rw [add_comm]
    exact g

theorem kill_one (hi : μ i = 0) (s : Half) :
    (M).obj.ρ (dp D s i 1) (vector D o p μ c) = 0 := by
  let v := fun z => (M).obj.ρ (dp D s i 1) (term D o p μ c z)
  let e := flip D o p μ i hi
  have h : (2 : k) • (∑ z, v z) = 0 := by
    rw [two_smul]
    nth_rw 2 [← Equiv.sum_comp e v]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun z _ => cancel D o p μ i c hc hi s z
  rw [vector, map_sum]
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem highest (z : Fibre D o p μ) (hz : c z.val.1 = 1) :
    GradedHighest μ (M) (vector D o p μ c) := by
  refine ⟨⟨⟨toral D o p μ c, ?_⟩, ?_⟩, nonzero D o p μ c z hz, projected D o p μ c⟩
  · intro j n hn
    by_cases h : μ j = 0 ∧ n = 1
    · rw [h.2]
      exact kill_one D o p μ j c hc h.1 .pos
    rw [vector, map_sum]
    refine Finset.sum_eq_zero fun w _ => kill_term D o p μ j c .pos n w ?_
    have := value D o p μ j w
    have := o.bound w.val.1 j
    have := p.bound w.val.2 j
    simp only [source]
    split_ifs <;> omega
  · intro j n hn
    by_cases h : μ j = 0 ∧ n = 1
    · rw [h.2]
      exact kill_one D o p μ j c hc h.1 .neg
    rw [vector, map_sum]
    refine Finset.sum_eq_zero fun w _ => kill_term D o p μ j c .neg n w ?_
    have := value D o p μ j w
    have := o.bound w.val.1 j
    have := p.bound w.val.2 j
    simp only [source]
    split_ifs <;> omega

end Pair

variable [CharZero k] [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Ω]
  [Fintype Γ] [DecidableEq Γ]

/-- Every dominant sum of two minuscule orbit points is realized by a nonzero
highest vector in the tensor product, including at roots of unity. -/
theorem realizable_pair (hA : D.A.det ≠ 0) (μ : ι → ℕ) (x : Ω) (y : Γ)
    (h : ∀ i, o.label x i + p.label y i = (μ i : ℤ)) : Realizable D μ := by
  obtain ⟨c,hx,hc⟩ := Pair.coefficients D o hA x
  exact ⟨_, _, Pair.highest D o p μ c hc ⟨(x,y), funext h⟩ hx⟩

end CatLib.QuantumGroup.MinusculeOrbit
