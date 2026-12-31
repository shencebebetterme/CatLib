/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:35:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoordinateProbes

/-! # Integral coordinate projections from curves through geometric points -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

variable {j : J} {r : Fin p} {t : E} {V : ValuationSubring E} {m : ℕ} {W : Subring E}

open MvPolynomial IntermediateField

variable {b : MvPolynomial J k}

/-- Ramification-controlled probes through the torus and each axis. In a
direction tangent to a boundary component, the other coordinates can be made
to vanish to arbitrarily high order. -/
def Probes (p : ℕ) (z : J → K) (D : Subring K) (b : MvPolynomial J k)
    (L : IntermediateField k K) : Prop :=
  ∀ H : Set K, H.Finite → H ⊆ L → ∀ (j : J) (n : ℕ) (B : MvPolynomial J k)
    (x : J → k), aeval x b ≠ 0 → aeval x B = 0 →
      ((∀ i, x i ≠ 0) ∨ ∃ i, x i = 0 ∧ X i ∣ B) →
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (f : PartialMap K E)
      (V : ValuationSubring E) (W : Subring E) (t : E) (m : ℕ),
      Probe p z D j H f V W t m ∧
      (∀ A : MvPolynomial J k, V.valuation (f.val (aeval z A)) < 1 → aeval x A = 0) ∧
      ∃ u, V.valuation u < 1 ∧ f.val (aeval z B) = u * scale t m p ^ n

theorem Probes.integral [Fintype J] [IsAlgClosed k] [Fact p.Prime]
    (h : Probes p z D b L) (c : Parameters (algebraMap k K) z D b)
    {I : Type} [Fintype I] (v : I → (J → Fin p) → K) (mv : ∀ i l, v i l ∈ L)
    (int : ∀ i, IsIntegral D (part z (v i) S U)) (hj : j ∈ U) (r : Fin p)
    (mf : ∀ l, symmetric (fun i => part z (v i) (select S j r) (U.erase j)) l ∈
      adjoin k (range z)) (i : I) :
    IsIntegral D (part z (v i) (select S j r) (U.erase j)) := by
  let w (i) := part z (v i) (select S j r) (U.erase j)
  apply integral_of_symmetric w i
  intro l
  apply pole_test c (mf l)
  intro A B _ e x hx hz case
  let H := range (fun t : I × (J → Fin p) => v t.1 t.2)
  have sub : H ⊆ L := by rintro _ ⟨t,rfl⟩; exact mv _ _
  obtain ⟨E,_,_,f,V,W,t,m,q,ctr,u,small,eq⟩ :=
    h H (finite_range _) sub j (Fintype.card I) B x hx hz case
  have g (i) : w i ∈ f.dom ∧ scale t m p * f.val (w i) ∈ V :=
    q.bound (fun j => c.le (poly_coord _ _ j)) (fun k => ⟨(i,k),rfl⟩) (int i) hj r
  obtain ⟨a,d⟩ := f.symmetric_val (v := w) (fun i => (g i).1) l
  have s : scale t m p ^ Fintype.card I * symmetric (f.val ∘ w) l ∈ V :=
    symmetric_bound (B := V.toSubring) q.scale_mem _ (fun i => (g i).2) l
  apply ctr
  change aeval z B * symmetric w l = aeval z A at e
  rw [← e,f.mul (x := aeval z B) (q.le (c.le ⟨B,rfl⟩)) a,eq,d,mul_assoc,map_mul]
  exact (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr s)).trans_lt small

variable [Fintype J] [IsAlgClosed k] [Fact p.Prime] [IsAlgClosed K]
    [Algebra (adjoin k (range z)) L] [IsScalarTower (adjoin k (range z)) L K]
    [FiniteDimensional (adjoin k (range z)) L] [IsGalois (adjoin k (range z)) L]
    [Algebra.IsAlgebraic (adjoin k (range z)) K]

theorem Probes.splits (h : Probes p z D b L) (c : Parameters (algebraMap k K) z D b) :
    Splits p z D L := by
  let F := adjoin k (range z)
  have mz (i) : z i ∈ F := subset_adjoin _ _ (mem_range_self i)
  intro a ma S U m j hj r
  have mem : part z a (select S j r) (U.erase j) ∈ L :=
    part_mem (fun i => layer_sub (mz i)) ma
  refine ⟨mem,?_⟩
  obtain ⟨I,_,g,i,eq,sub⟩ := conjugates (F := F) mem
  let v (t : I) := g t ∘ a
  have act_part (A B t) : g t (part z a A B) = part z (v t) A B := by
    have e : (g t).toRingHom ∘ z = z := funext fun k => fixes (mz k) (g t)
    exact (part_map (g t).toRingHom).trans (by rw [e]; rfl)
  have mf (l) := sub l
  simp_rw [act_part] at mf
  have int (t) : IsIntegral D (part z (v t) S U) := by
    rw [← act_part]
    exact (chart_stable c.normal.le (g t) _ m).2
  rw [act_part] at eq
  rw [← eq]
  exact h.integral c v (fun t l => layer_stable (g t) (ma l)) int hj r mf i

theorem Probes.noInertia [CharP k p] [PerfectRing k p]
    (h : Probes p z D b L) (c : Parameters (algebraMap k K) z D b) :
    NoInertia (adjoin k (range z)) L D :=
  (h.splits c).noInertia c

end Axis

end CatLib.Frobenius.External.Companion.Specialization
