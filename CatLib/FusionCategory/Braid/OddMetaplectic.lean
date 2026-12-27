/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The fusion table is adapted from quantum-topology 4934c65,
Metaplectic/FusionRules.lean.
-/
module

public import CatLib.FusionCategory.Braid.NeutralTwo
public import CatLib.FusionCategory.Braid.WeaklyGroupTheoretical
public import Mathlib.Data.Nat.Dist

/-!
# Property F from the odd metaplectic fusion rules

For the fusion rules of SO(2n+1) at level two the two spin labels form the
odd component. The two spin rows force the even dimensions to be one and
two, so the neutral category is solvable by the prime-degree criterion.
Solvability extends to the entire category, giving property F without
a unitarity or modularity hypothesis.

See Gustafson, Rowell and Ruan, Theorem 1 (quantum-topology R269).
-/

@[expose] public section
noncomputable section
namespace CatLib.Metaplectic
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The two lines, n pairs of opposite nonzero residues modulo 2n+1,
and the two spin objects. -/
inductive OddLabel (n : ℕ)
  | line (a : Fin 2)
  | pair (i : Fin n)
  | spin (a : Fin 2)
  deriving DecidableEq

namespace OddLabel
variable {n : ℕ}

/-- The pair of residues indexed by the smaller positive residue. -/
def folded (i : ℕ) : Multiset (OddLabel n) :=
  if h : 1 ≤ i ∧ i ≤ n then {pair ⟨i-1,by omega⟩} else 0

/-- Products with multiplicities, with pair index i corresponding to i+1. -/
def product : OddLabel n → OddLabel n → Multiset (OddLabel n)
  | .line a, .line b => {line (a+b)}
  | .line _, .pair i | .pair i, .line _ => {pair i}
  | .line a, .spin b | .spin b, .line a => {spin (a+b)}
  | .spin a, .spin b => line (a+b) ::ₘ Finset.univ.val.map pair
  | .spin _, .pair _ | .pair _, .spin _ => {spin 0} + {spin 1}
  | .pair i, .pair j =>
      let s := i.val + j.val + 2
      let t := folded (n := n) (min s (2*n+1-s))
      if i = j then ({line 0} + {line 1}) + t else t + folded (Nat.dist i.val j.val)

/-- The two spin objects have odd degree. -/
def degree : OddLabel n → Multiplicative (ZMod 2)
  | .spin _ => Multiplicative.ofAdd 1
  | _ => 1

private theorem degree_folded (a : OddLabel n) (i : ℕ) (h : a ∈ folded i) :
    a.degree = 1 := by
  unfold folded at h
  split at h
  · rw [Multiset.mem_singleton.mp h]
    rfl
  · simp at h

theorem degree_product (a b c : OddLabel n) (h : c ∈ product a b) :
    c.degree = a.degree * b.degree := by
  cases a <;> cases b <;> simp only [product,Multiset.mem_singleton,
    Multiset.mem_add,Multiset.mem_cons,Multiset.mem_map,degree,one_mul,mul_one] at h ⊢
  all_goals try subst c; rfl
  all_goals try rcases h with rfl | rfl <;> rfl
  · split at h
    · simp only [Multiset.mem_add,Multiset.mem_singleton] at h
      rcases h with (rfl|rfl)|hc
      · rfl
      · rfl
      · exact degree_folded _ _ hc
    · exact (Multiset.mem_add.mp h).elim (degree_folded _ _) (degree_folded _ _)
  · rcases h with rfl|⟨i,_,rfl⟩ <;> exact (show (1 : Multiplicative (ZMod 2)) =
      Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 by decide)

end OddLabel

open OddLabel
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {n : ℕ} (e : OddLabel n ≃ SimpleClass C)

/-- A numbering realizing the odd metaplectic coefficients. -/
def HasOddRules (k : Type*) [Field k] {C : Type*}
    [Category* C] [FusionCategory k C] {n : ℕ} (e : OddLabel n ≃ SimpleClass C) : Prop :=
  ∀ a b c, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = (product a b).count c

variable [Fintype (SimpleClass C)] (h : HasOddRules k e)

/-- The spin parity grading is independent of a choice of braiding. -/
def oddGrading (h : HasOddRules k e) : FusionGrading k C (Multiplicative (ZMod 2)) where
  degree i := (e.symm i).degree
  mul_degree i j l nz := by
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    obtain ⟨c,rfl⟩ := e.surjective l
    change (fusionClassBasis k).repr (fusionClassBasis k (e a) * fusionClassBasis k (e b)) (e c) ≠ 0 at nz
    rw [fusionClassBasis_mul_coeff,h] at nz
    simp only [Equiv.symm_apply_apply]
    have nz' : (product a b).count c ≠ 0 := by exact_mod_cast nz
    exact degree_product a b c (Multiset.count_pos.mp (Nat.pos_of_ne_zero nz'))

theorem oddGrading_faithful (h : HasOddRules k e) : (oddGrading e h).IsFaithful := by
  intro g
  have h' : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  rcases h' with rfl | rfl
  · exact ⟨e (.line 0), by simp [oddGrading,degree]⟩
  · exact ⟨e (.spin 0), by simp [oddGrading,degree]⟩

local notation "d" => fun a => fusionFPDim k (SimpleClass.rep (e a))

include h in
private theorem dim_product (a b : OddLabel n) :
    (d) a * (d) b =
      ∑ i : SimpleClass C, ((product a b).count (e.symm i) : ℝ) * fusionFPDim k i.rep := by
  rw [← fusionFPDim_tensor,fusionFPDim_sum_simples]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c,rfl⟩ := e.surjective i
  rw [Equiv.symm_apply_apply,← h]
  rfl

include h in
private theorem line_spin (i j : Fin 2) :
    (d) (.line i) * (d) (.spin j) = (d) (.spin (i+j)) := by
  rw [dim_product e h]
  simp [product,Multiset.count_singleton,Equiv.symm_apply_eq]

include h in
private theorem pair_spin (i : Fin n) :
    (d) (.pair i) * (d) (.spin 0) = (d) (.spin 0) + (d) (.spin 1) := by
  rw [dim_product e h]
  simp only [product,Multiset.count_add,Multiset.count_singleton,Equiv.symm_apply_eq,
    Nat.cast_add,add_mul,Finset.sum_add_distrib]
  simp

include h in
/-- The even part has only the dimensions one and two, including when
the spin dimension is an integer. -/
theorem even_small (i : SimpleClass C) (hi : (oddGrading e h).degree i = 1) :
    fusionFPDim k i.rep = 1 ∨ fusionFPDim k i.rep = 2 := by
  have pos (x : OddLabel n) : 0 < (d) x := fusionFPDim_rep_pos k (e x)
  have lines (j : Fin 2) : (d) (.line j) = 1 := by
    have a := line_spin e h j 0
    have b := line_spin e h j j
    rw [add_zero] at a
    rw [show j+j = 0 by fin_cases j <;> rfl] at b
    have sq : (d) (.line j) ^ 2 = 1 := by
      apply mul_right_cancel₀ (pos (.spin 0)).ne'
      rw [pow_two,mul_assoc,a,b,one_mul]
    exact (sq_eq_one_iff.mp sq).resolve_right (by linarith [pos (.line j)])
  have spins : (d) (.spin 0) = (d) (.spin 1) := by
    simpa only [lines,one_mul,add_zero] using line_spin e h 1 0
  obtain ⟨a,rfl⟩ := e.surjective i
  cases a with
  | line j => exact .inl (lines j)
  | pair j =>
    right
    apply mul_right_cancel₀ (pos (.spin 0)).ne'
    rw [pair_spin e h,← spins,two_mul]
  | spin j =>
    simp only [oddGrading,Equiv.symm_apply_apply,degree] at hi
    exact absurd hi (by decide)

variable [CharZero k] [BraidedCategory C]

omit [Fintype (SimpleClass C)] in
include h in
theorem solvable_of_odd_rules : IsSolvableFusion k C := by
  let := BraidedFusionCategory.ofExisting k C
  let := SimpleClass.fintype k C
  exact (oddGrading e h).solvable_of_small_neutral (oddGrading_faithful e h) (even_small e h)

omit [Fintype (SimpleClass C)] in
include h in
/-- Gustafson–Rowell–Ruan for all odd metaplectic fusion rules. -/
theorem propertyF_of_odd_rules : PropertyF C :=
  (weaklyGroupTheoretical_of_solvable k (solvable_of_odd_rules e h)).propertyF

end CatLib.Metaplectic
