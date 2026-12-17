/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:11:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.MinusculeWord
public import CatLib.HopfAlgebra.Quantum.ShortWeights

/-! # Contracting two opposite strings of weight vectors

A pair of dual strings for a chain of simple roots gives a highest
vector for the ambient quantum group if all remaining coordinates
are nonnegative. The coefficients of successive terms are in ratio
`-q⁻¹`, as determined by the coproduct convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open MinusculeOrbit Module TensorProduct
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] {D : Datum k ι} (X Y : WeightModule D)

/-- Homogeneous vectors on which each root operator can take at most one step. -/
structure ShortVector (μ : ι → ℤ) (x : X.obj.V) : Prop where
  proj : X.p.proj μ x = x
  weight : HasWeight D X.obj μ x
  kills (s : Half) (i : ι) (m : ℕ) (h : (if μ i = source s then 1 else 0) < m) :
    X.obj.ρ (dp D s i m) x = 0

namespace ShortVector
variable {X} {x : X.obj.V} {μ : ι → ℤ} (h : ShortVector X μ x)

include h

theorem support (j : X.Index) (hj : X.p.basis.repr x j ≠ 0) : X.p.degree j = μ := by
  have e := X.p.proj_repr μ x j
  by_contra hn
  rw [h.proj, ite_eq_right hn] at e
  exact hj e

theorem zero (s : Half) (i : ι) (hi : μ i ≠ source s) :
    X.obj.ρ (dp D s i 1) x = 0 := h.kills s i _ (by simp [hi])

end ShortVector

variable {m : ℕ}
local notation "J" => Fin (m + 1)

/-- Data for the invariant pairing along an ordered chain. Each simple
root either joins two consecutive terms or is nonnegative on every term. -/
structure ChainPair (a : ι → ℕ) (m : ℕ) where
  x : Fin (m+1) → X.obj.V
  y : Fin (m+1) → Y.obj.V
  μ : Fin (m+1) → ι → ℤ
  ν : Fin (m+1) → ι → ℤ
  left (j) : ShortVector X (μ j) (x j)
  right (j) : ShortVector Y (ν j) (y j)
  total (j) : μ j + ν j = (fun i => (a i : ℤ))
  start : x 0 ≠ 0 ∧ y 0 ≠ 0
  distinct (j) : j ≠ 0 → μ j ≠ μ 0
  node (i) : (∀ j, 0 ≤ μ j i ∧ 0 ≤ ν j i) ∨
    ∃ l : Fin m, D.param i = D.q ∧
      μ l.castSucc i = 1 ∧ ν l.castSucc i = -1 ∧ μ l.succ i = -1 ∧ ν l.succ i = 1 ∧
      X.obj.ρ (dp D .neg i 1) (x l.castSucc) = x l.succ ∧
      X.obj.ρ (dp D .pos i 1) (x l.succ) = x l.castSucc ∧
      Y.obj.ρ (dp D .neg i 1) (y l.succ) = y l.castSucc ∧
      Y.obj.ρ (dp D .pos i 1) (y l.castSucc) = y l.succ ∧
      ∀ j, j ≠ l.castSucc → j ≠ l.succ → μ j i = 0 ∧ ν j i = 0

namespace ChainPair
variable [CharZero k] {X Y} {a : ι → ℕ} (c : ChainPair X Y a m)
local notation "T" => WeightModule.tensor X Y

/-- The vector dual to the two chains with the specialization's coproduct convention. -/
def contraction : (T).obj.V :=
  ∑ j, (-(D.q : k)⁻¹) ^ j.val • (c.x j ⊗ₜ[k] c.y j)

private theorem term_proj (j : J) : (T).p.proj (fun i => (a i : ℤ))
    (c.x j ⊗ₜ[k] c.y j) = c.x j ⊗ₜ[k] c.y j := by
  rw [← c.total j]
  exact WeightModule.proj_tmul X Y (c.left j).proj (c.right j).proj

omit [CharZero k] in
private theorem exists_coordinate {Z : WeightModule D} {v : Z.obj.V} (hv : v ≠ 0) :
    ∃ i, Z.p.basis.repr v i ≠ 0 := by
  by_contra! h
  exact hv (Z.p.basis.ext_elem fun i => by simp [h])

theorem nonzero : c.contraction ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_coordinate (Z := X) c.start.1
  obtain ⟨v,hv⟩ := exists_coordinate (Z := Y) c.start.2
  intro he
  have h := congrArg (fun z => (X.p.basis.tensorProduct Y.p.basis).repr z (u,v)) he
  simp only [contraction, map_sum, Finsupp.finsetSum_apply, map_smul, Finsupp.smul_apply,
    Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)] at h
  · exact mul_ne_zero hv hu (by simpa using h)
  · intro j _ hj
    have hz : X.p.basis.repr (c.x j) u = 0 := by
      by_contra hn
      exact c.distinct j hj (((c.left j).support u hn).symm.trans ((c.left 0).support u hu))
    rw [hz, mul_zero, mul_zero]

private theorem kill_term (s : Half) (i : ι) (j : J) (n : ℕ)
    (hn : (if c.μ j i = source s then 1 else 0) + (if c.ν j i = source s then 1 else 0) < n) :
    (T).obj.ρ (dp D s i n) (c.x j ⊗ₜ[k] c.y j) = 0 :=
  kills_tensor D s i ((c.left j).kills s i) ((c.right j).kills s i) hn

theorem annihilates (s : Half) (i : ι) (n : ℕ)
    (hn : (match s with | .pos => 0 | .neg => a i) < n) :
    (T).obj.ρ (dp D s i n) c.contraction = 0 := by
  rw [contraction, map_sum]
  rcases c.node i with h | ⟨l,hq,hx,hy,hx',hy',fx,ex,fy,ey,hz⟩
  · apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, c.kill_term, smul_zero]
    have hs : c.μ j i + c.ν j i = (a i : ℤ) := congrFun (c.total j) i
    have := h j
    cases s <;> dsimp at hn <;> simp only [source] <;> split_ifs <;> omega
  have hn' : 0 < n := by cases s <;> omega
  rw [← Finset.sum_subset (Finset.subset_univ ({l.castSucc,l.succ} : Finset J)) (by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    obtain ⟨h₁,h₂⟩ := hz j hj.1 hj.2
    rw [map_smul, c.kill_term, smul_zero]
    cases s <;> simpa [h₁,h₂,source] using hn')]
  rw [Finset.sum_pair (show l.castSucc ≠ l.succ by simp [Fin.ext_iff]), map_smul, map_smul]
  by_cases hm : n = 1
  · subst n
    have ep := step_tensor D s i (c.left l.castSucc).weight (c.right l.castSucc).weight
    have eq := step_tensor D s i (c.left l.succ).weight (c.right l.succ).weight
    erw [ep, eq]
    have cancel (z : (T).obj.V) :
        (-(D.q : k)⁻¹) ^ l.val • z +
          (-(D.q : k)⁻¹) ^ (l.val+1) • ((D.q : k) • z) = 0 := by
      rw [pow_succ, smul_smul, mul_assoc, neg_mul, inv_mul_cancel₀ D.q.ne_zero,
        mul_neg_one, neg_smul, add_neg_cancel]
    cases s
    · rw [(c.left _).zero _ _ (by rw [hx,source]; decide), ey, ex,
        (c.right _).zero _ _ (by rw [hy',source]; decide)]
      simpa [leftExp, rightExp, hx, hy', hq, weight] using cancel (c.x l.castSucc ⊗ₜ[k] c.y l.succ)
    · rw [fx, (c.right _).zero _ _ (by rw [hy,source]; decide),
        (c.left _).zero _ _ (by rw [hx',source]; decide), fy]
      simpa [leftExp, rightExp, hy, hx', hq, weight] using cancel (c.x l.succ ⊗ₜ[k] c.y l.castSucc)
  have hn₂ : 1 < n := by omega
  rw [c.kill_term, c.kill_term, smul_zero, smul_zero, add_zero] <;>
    cases s <;> norm_num [source, hx, hy, hx', hy'] <;> omega

theorem highest : GradedHighest a (T) c.contraction := by
  have hp : (T).p.proj (fun i => (a i : ℤ)) c.contraction = c.contraction := by
    rw [contraction, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, c.term_proj]
  exact ⟨⟨⟨(T).hasWeight_of_proj hp,c.annihilates .pos⟩,c.annihilates .neg⟩,c.nonzero,hp⟩

end ChainPair
end CatLib.QuantumGroup.Lusztig
