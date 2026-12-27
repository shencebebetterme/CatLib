/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.OperatorAlgebra.Planar.Embedding.Vertices
public import CatLib.OperatorAlgebra.FiniteTrace.Corners

@[expose] public section
namespace CatLib
open FiniteTrace

/-
Finiteness and connectedness of the graph of a system of vertices.
-/



/-!
# The shape of the principal graph

The dimension of the space between two projections only depends on their classes and is symmetric,
so the number of edges between two vertices does not depend on the representatives.  There is a
single vertex of depth zero, every vertex of positive depth has an edge to a vertex one level
lower, and when the ideal of some level is everything there are only finitely many vertices.

## Main results

* `FiniteTrace.IsPosTrace.finrank_corner_congr`, `FiniteTrace.finrank_corner_comm`.
* `PlanarEmbedding.VertexSystem.existsUnique_root`, `exists_count_ne_zero`, `induction_on_root`.
* `PlanarEmbedding.VertexSystem.finite_vertices`.
-/

noncomputable section

namespace PlanarEmbedding

open SubfactorCalculus Module
open scoped ComplexConjugate



variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SubfactorCalculus

namespace EndBox

variable {K : SubfactorCalculus W} {n : ℕ}

/-- Adding a string is multiplicative. -/
theorem addStrand_mul (x y : K.EndBox n) : addStrand (x * y) = addStrand x * addStrand y := by
  refine ext ?_
  rw [val_mul, val_addStrand, val_addStrand, val_addStrand, val_mul,
    K.cup_act (r := n + 1) (val_mem x)
      (K.mem_of_eq (K.cup_mem (val_mem y) (Nat.le_add_right n n)) (by omega))]
  exact ((K.act_cup (q := 0) ⟨n, rfl⟩ (val_mem x) (val_mem y) (Nat.zero_le _)).trans
    (by rw [Nat.add_zero])).symm

/-- Adding a string commutes with the adjoint. -/
theorem star_addStrand (x : K.EndBox n) : star (addStrand x) = addStrand (star x) := by
  refine ext ?_
  rw [val_star, val_addStrand, val_addStrand, K.adj_cup (val_mem x) (Nat.le_add_right n n),
    Nat.add_sub_cancel, val_star]

/-- Adding a string to the identity gives the identity. -/
theorem addStrand_one : addStrand (1 : K.EndBox n) = 1 := by
  refine ext ?_
  rw [val_addStrand, val_one, val_one, K.idn_succ]

/-- Adding a string is additive. -/
theorem addStrand_sum {ι : Type*} (s : Finset ι) (f : ι → K.EndBox n) :
    addStrand (∑ i ∈ s, f i) = ∑ i ∈ s, addStrand (f i) := by
  refine ext ?_
  simp only [val_addStrand, map_sum]

/-- Equivalent projections stay equivalent with a string added. -/
theorem projEquiv_addStrand {p q : K.EndBox n} (h : ProjEquiv p q) :
    ProjEquiv (addStrand p) (addStrand q) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨addStrand u, by rw [star_addStrand, ← addStrand_mul],
    by rw [star_addStrand, ← addStrand_mul]⟩

/-- The ideal of fewer strings, on `n` strings, is a two-sided ideal. -/
theorem mul_mem_through {x y : K.EndBox n} (h : val x ∈ K.through n ∨ val y ∈ K.through n) :
    val (x * y) ∈ K.through n := by
  rw [val_mul]
  exact h.elim (fun hx => K.through_act (val_mem y) hx) fun hy => K.act_through (val_mem x) hy

/-- A minimal projection is in the ideal when some product of it with an element of the ideal is
not zero. -/
theorem mem_through_of_mul_ne_zero {q x : K.EndBox n} (hq : IsMinimalProj q)
    (hx : val x ∈ K.through n) (h : x * q ≠ 0) : val q ∈ K.through n := by
  obtain ⟨c, hc⟩ := hq.2.2 (star x * x)
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    refine h ((isPosTrace n).star_mul_self_eq_zero.1 ?_)
    rw [star_mul, hq.1.isSelfAdjoint.star_eq]
    simpa only [mul_assoc] using hc
  have h1 : val (q * (star x * x) * q) ∈ K.through n :=
    mul_mem_through (Or.inl (mul_mem_through (Or.inr (mul_mem_through (Or.inr hx)))))
  rw [hc, map_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hc0] using Submodule.smul_mem _ c⁻¹ h1

/-- A box without strings is a multiple of the identity. -/
theorem eq_coeff_smul_one (x : K.EndBox 0) : x = K.coeff (val x) • 1 :=
  ext (by rw [map_smul, val_one]; exact K.eq_coeff_smul (val_mem x))

/-- The identity on no strings is not zero. -/
theorem one_ne_zero : (1 : K.EndBox 0) ≠ 0 := fun h => by
  have := congrArg (fun x => K.coeff (val x)) h
  simp [K.coeff_unit] at this

/-- The identity on no strings is a minimal projection. -/
theorem isMinimalProj_one : IsMinimalProj (1 : K.EndBox 0) :=
  ⟨IsStarProjection.one _, one_ne_zero,
    fun x => ⟨K.coeff (val x), by rw [one_mul, mul_one]; exact eq_coeff_smul_one x⟩⟩

/-- The only minimal projection on no strings is the identity. -/
theorem eq_one_of_isMinimalProj {p : K.EndBox 0} (hp : IsMinimalProj p) : p = 1 :=
  ((isMinimalProj_one.eq_zero_or_eq hp.1.isIdempotentElem (one_mul p) (mul_one p)).resolve_left
    hp.ne_zero)

end EndBox

end SubfactorCalculus

namespace VertexSystem

variable {K : SubfactorCalculus W} {Vtx : ℕ → Type*} (S : VertexSystem K Vtx)

/-- The number of edges may be computed on any representatives. -/
theorem count_eq {n : ℕ} (a : Vtx n) (b : Vtx (n + 1)) {p : K.EndBox n} {q : K.EndBox (n + 1)}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpa : ProjEquiv p (S.rep n a))
    (hqb : ProjEquiv q (S.rep (n + 1) b)) :
    S.count a b = finrank ℂ (corner q (EndBox.addStrand p)) := by
  rw [count, (EndBox.isPosTrace (n + 1)).finrank_corner_congr
    (EndBox.isStarProjection_addStrand (S.minimal n a).1) (EndBox.isStarProjection_addStrand hp)
    (S.minimal (n + 1) b).1 hq (EndBox.projEquiv_addStrand hpa.symm) hqb.symm]
  exact finrank_corner_comm (EndBox.isStarProjection_addStrand hp) hq

/-- There is exactly one vertex of depth zero, represented by the empty diagram. -/
theorem existsUnique_root : ∃! a : Vtx 0, S.rep 0 a = 1 := by
  obtain ⟨a, -⟩ := S.exhaust 0 1 EndBox.isMinimalProj_one fun h =>
    EndBox.one_ne_zero (EndBox.ext ((Submodule.mem_bot ℂ).1 h |>.trans (map_zero EndBox.val).symm))
  exact ⟨a, EndBox.eq_one_of_isMinimalProj (S.minimal 0 a), fun b hb => S.inj 0 b a (by
    rw [hb, EndBox.eq_one_of_isMinimalProj (S.minimal 0 a)]
    exact ProjEquiv.refl (IsStarProjection.one _))⟩

include S in
/-- All vertices of depth zero are equal. -/
theorem root_eq (a b : Vtx 0) : a = b :=
  ExistsUnique.unique S.existsUnique_root (EndBox.eq_one_of_isMinimalProj (S.minimal 0 a))
    (EndBox.eq_one_of_isMinimalProj (S.minimal 0 b))

/-- Every vertex of positive depth has an edge to a vertex one level lower. -/
theorem exists_count_ne_zero {n : ℕ} (b : Vtx (n + 1)) : ∃ a : Vtx n, S.count a b ≠ 0 := by
  obtain ⟨m, e, he, -, hsum⟩ :=
    (EndBox.isPosTrace (K := K) n).exists_decomposition (IsStarProjection.one _)
  obtain ⟨i, hi⟩ : ∃ i, EndBox.addStrand (e i) * S.rep (n + 1) b ≠ 0 := by
    by_contra! h
    refine (S.minimal (n + 1) b).ne_zero ?_
    calc S.rep (n + 1) b = EndBox.addStrand (∑ i, e i) * S.rep (n + 1) b := by
          rw [hsum, EndBox.addStrand_one, one_mul]
      _ = 0 := by
          rw [EndBox.addStrand_sum, Finset.sum_mul]
          exact Finset.sum_eq_zero fun i _ => h i
  have hout : EndBox.val (e i) ∉ K.through n := fun hmem =>
    S.not_mem (n + 1) b (EndBox.mem_through_of_mul_ne_zero (S.minimal (n + 1) b)
      (by rw [EndBox.val_addStrand]; exact K.cup_mem_through hmem) hi)
  obtain ⟨a, ha⟩ := S.exhaust n (e i) (he i).1 hout
  refine ⟨a, ?_⟩
  rw [S.count_eq a b (he i).1.1 (S.minimal (n + 1) b).1 ha
    (ProjEquiv.refl (S.minimal (n + 1) b).1),
    finrank_corner_comm (S.minimal (n + 1) b).1 (EndBox.isStarProjection_addStrand (he i).1.1)]
  intro h0
  have hbot := Submodule.finrank_eq_zero.1 h0
  have hmem := mul_mul_mem_corner (EndBox.addStrand (e i)) 1 (S.rep (n + 1) b)
  rw [hbot, Submodule.mem_bot, mul_one] at hmem
  exact hi hmem

/-- What holds at depth zero and passes upwards along edges holds at every vertex: the graph is
connected. -/
theorem induction_on_root {P : (Σ n, Vtx n) → Prop} (h0 : ∀ a : Vtx 0, P ⟨0, a⟩)
    (hstep : ∀ {n} (a : Vtx n) (b : Vtx (n + 1)), S.count a b ≠ 0 → P ⟨n, a⟩ → P ⟨n + 1, b⟩)
    (v : Σ n, Vtx n) : P v := by
  obtain ⟨n, a⟩ := v
  induction n with
  | zero => exact h0 a
  | succ n ih =>
    obtain ⟨c, hc⟩ := S.exists_count_ne_zero a
    exact hstep c a hc (ih c)

include S in
/-- At every depth there are finitely many vertices. -/
theorem finite_level (n : ℕ) : Finite (Vtx n) := by
  obtain ⟨s, hs, -, hall⟩ := (EndBox.isPosTrace (K := K) n).exists_reps
  choose f hf hf' using fun a : Vtx n => hall _ (S.minimal n a)
  refine Finite.of_injective (fun a => (⟨f a, hf a⟩ : s)) fun a b h => S.inj n a b ?_
  have h' : f a = f b := congrArg Subtype.val h
  exact (hf' a).trans (S.minimal n a).1.isIdempotentElem (S.minimal n b).1.isIdempotentElem
    (h' ▸ (hf' b).symm)

include S in
/-- Above a level whose ideal is everything there is no vertex. -/
theorem lt_of_through_eq_gr {k : ℕ} (h : K.through k = K.gr false (k + k)) (v : Σ n, Vtx n) :
    v.1 < k := by
  by_contra! hk
  exact S.not_mem v.1 v.2 (K.through_eq_gr_of_le h hk ▸ EndBox.val_mem _)

include S in
/-- With finite depth there are finitely many vertices. -/
theorem finite_vertices {k : ℕ} (h : K.through k = K.gr false (k + k)) :
    Finite (Σ n, Vtx n) := by
  have := S.finite_level
  refine Finite.of_injective
    (β := Σ n : Fin k, Vtx n) (fun v => ⟨⟨v.1, S.lt_of_through_eq_gr h v⟩, v.2⟩) ?_
  rintro ⟨n, a⟩ ⟨m, b⟩ hab
  simp only [Sigma.mk.injEq, Fin.mk.injEq] at hab
  obtain ⟨rfl, h⟩ := hab
  obtain rfl := eq_of_heq h
  rfl

end VertexSystem

end PlanarEmbedding

end
