/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:22:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceOnKernel
public import CatLib.FusionCategory.Frobenius.BoundedSequences
public import CatLib.FusionCategory.Frobenius.InvariantBasis
import Mathlib.Analysis.SpecificLimits.Basic

/-! # From traces near the identity to traces on cosets

The modulus is uniform over groups and representations of fixed rank.
A sequence of counterexamples would give an actual representation of
the product group over a characteristic zero field. Its trace would
be constant on the product of the normal subgroups but nonconstant
on a coset. No common locally compact coefficient field is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology

variable {K I : Type} [NormedField K] [Fintype I] [DecidableEq I]

namespace boundedSequences

private def combine {G : ℕ → Type} [∀ n, Group (G n)]
    (M : ∀ n, G n →* Matrix I I K) (h : ∀ n x i j, ‖M n x i j‖ ≤ 1) :
    (∀ n, G n) →* Matrix I I (R K) where
  toFun x := Matrix.of fun i j => ⟨fun n => M n (x n) i j,1,fun n => h n _ _ _⟩
  map_one' := by
    ext i j n
    change M n 1 i j = eval K n ((1 : Matrix I I (R K)) i j)
    rw [map_one,Matrix.one_apply,Matrix.one_apply,apply_ite (eval K n),map_one,map_zero]
  map_mul' x y := by
    ext i j n
    change M n (x n * y n) i j = eval K n _
    rw [map_mul,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    rfl

private theorem eval_combine {G : ℕ → Type} [∀ n, Group (G n)]
    (M : ∀ n, G n →* Matrix I I K) (h : ∀ n x i j, ‖M n x i j‖ ≤ 1)
    (x : ∀ n, G n) (n : ℕ) : eval K n (combine M h x).trace = (M n (x n)).trace := by
  rw [Matrix.trace,Matrix.trace,map_sum]
  rfl

private theorem map_trace {F : Type} [Field F] (π : R K →+* F) (T : Matrix I I (R K)) :
    (π.mapMatrix T).trace = π T.trace := by
  rw [Matrix.trace,Matrix.trace,map_sum]
  rfl

variable [CharZero K]

theorem coset_limit {G : ℕ → Type} [∀ n, Group (G n)]
    (N : ∀ n, Subgroup (G n)) [hn : ∀ n, (N n).Normal]
    (M : ∀ n, G n →* Matrix I I K) (h : ∀ n x i j, ‖M n x i j‖ ≤ 1)
    (t : ∀ n, ∀ z ∈ N n, ‖(M n z).trace - (M n 1).trace‖ ≤ 1 / ((n : ℝ) + 1))
    (x y : ∀ n, G n) (hy : ∀ n, y n ∈ N n) {ε : ℝ} (pos : 0 < ε) :
    ∃ n, ‖(M n (x n * y n)).trace - (M n (x n)).trace‖ < ε := by
  obtain ⟨F,_,_,π,zero⟩ := residue K
  let L := combine M h
  let T := π.mapMatrix.toMonoidHom.comp L
  let H := Subgroup.pi univ N
  have : H.Normal := ⟨fun z hz a n _ => (hn n).conj_mem (z n) (hz n (mem_univ _)) (a n)⟩
  have eq (z : ∀ n, G n) : (T z).trace = π (L z).trace := map_trace π _
  have tr (z) (hz : z ∈ H) : (T z).trace = (T 1).trace := by
    rw [eq,eq,← sub_eq_zero,← map_sub]
    apply zero
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    change ‖eval K n ((L z).trace - (L 1).trace)‖ ≤ _
    rw [map_sub,eval_combine,eval_combine]
    exact t n (z n) (hz n (mem_univ _))
  have e := matrix_trace_on_coset T H tr x y (fun n _ => hy n)
  rw [eq,eq,← sub_eq_zero,← map_sub] at e
  by_contra! bad
  refine survives π pos ?_ e
  intro n
  change ε ≤ ‖eval K n ((L (x*y)).trace - (L x).trace)‖
  rw [map_sub,eval_combine,eval_combine]
  exact bad n

end boundedSequences
variable (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] in
/-- In fixed dimension and at a fixed place, a single tolerance
at the identity works for all cosets in all compact groups. -/
theorem uniform_coset_trace (κ : ℂ →+* K) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [CompactSpace G]
      (N : Subgroup G) [N.Normal] (ρ : Representation ℂ G V), PlaceContinuous κ ρ →
      (∀ z ∈ N, ‖κ (character ρ z) - κ (character ρ 1)‖ ≤ δ) →
      ∀ x, ∀ y ∈ N, ‖κ (character ρ (x*y)) - κ (character ρ x)‖ < ε := by
  have : CharZero K := ⟨fun a b h =>
    Nat.cast_injective (R := ℂ) (κ.injective (by rw [map_natCast,map_natCast,h]))⟩
  by_contra! bad
  choose G g t k N n ρ c near x y hy far using
    fun i : ℕ => bad (1/((i : ℝ)+1)) Nat.one_div_pos_of_nat
  choose M bd tr _ using fun i => integral_matrices (c i)
  obtain ⟨i,lt⟩ := boundedSequences.coset_limit N M bd
    (fun i z hz => by rw [tr,tr]; exact near i z hz) x y hy pos
  rw [tr,tr] at lt
  exact (far i).not_gt lt

end CatLib.Frobenius.External.Companion
