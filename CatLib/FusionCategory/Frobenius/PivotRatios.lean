/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:43:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PivotBasis
public import CatLib.FusionCategory.Frobenius.IndependentRatios

/-! # Rational parameters from an ordered list of pivots -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

variable {b : Fin (n+1) → Form n}


def ratios (b : Fin (n+1) → Form n) (x : Fin n → K) (i : Fin n) : K :=
  form x (b i.castSucc) / form x (b i.succ)

namespace Spanning
variable (s : Spanning b)
include s

theorem differences (D : Subring R) (v : Fin n → R)
    (z : ∀ a : Edge n, some (some a) ∈ range b → v a.val.1 - v a.val.2 ∈ D)
    (i j : Fin n) : v i - v j ∈ D := by
  let m (j) := v i - v j ∈ D
  have e : ∀ a : Edge n, some (some a) ∈ range b → m a.val.1 = m a.val.2 := by
    intro a t
    apply propext
    constructor
    · intro t'
      have r := D.add_mem t' (z a t)
      rwa [sub_add_sub_cancel] at r
    intro t'
    have r := D.sub_mem t' (z a t)
    rwa [sub_sub_sub_cancel_right] at r
  have y : m i := by simp [m]
  exact Eq.mp (s.connected m e i j) y

theorem coords (D : Subring R) (v : Fin n → R) (m : ∀ i, form v (b i) ∈ D)
    (a : R) (inv : a ∈ D) (one : a * n = 1) (j) : v j ∈ D := by
  have p (d) (h : d ∈ range b) : form v d ∈ D := by obtain ⟨i,rfl⟩ := h; exact m i
  have e := s.differences D v fun i hi => p _ hi
  have diff : (∑ i, (v j - v i)) ∈ D := D.sum_mem fun i _ => e j i
  have r := D.mul_mem inv (D.add_mem (show (∑ t, v t) ∈ D from p _ s.mass)
    diff)
  rwa [← recover,← mul_assoc,one,one_mul] at r

theorem pivot_field (L : IntermediateField k K) (v : Fin n → K)
    (h : ∀ d, form v d ≠ 0) (m : ∀ i, ratios b v i ∈ L) (j) : form v (b j) ∈ L := by
  have step (i : Fin n) : form v (b i.castSucc) ∈ L ↔ form v (b i.succ) ∈ L := by
    constructor
    · intro e
      have t := L.div_mem e (m i)
      rwa [ratios,div_div_eq_mul_div,mul_div_cancel_left₀ _ (h _)] at t
    intro e
    have t := L.mul_mem (m i) e
    rwa [ratios,div_mul_cancel₀ _ (h _)] at t
  have first (i) : form v (b 0) ∈ L ↔ form v (b i) ∈ L := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (step i)
  obtain ⟨u,hu⟩ := s.one
  exact (first _).mp ((first u).mpr (by rw [hu]; exact L.one_mem))

theorem field (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) :
    IntermediateField.adjoin k (range (ratios b x)) = IntermediateField.adjoin k (range x) := by
  let L := IntermediateField.adjoin k (range (ratios b x))
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rw [← field_eq h hn]
    rintro _ ⟨i,rfl⟩
    exact (fieldOf k (units h hn)).div_mem
      (IntermediateField.subset_adjoin k _ (mem_range_self (f := form x) _))
      (IntermediateField.subset_adjoin k _ (mem_range_self (f := form x) _))
  rintro _ ⟨j,rfl⟩
  exact s.coords L.toSubring x (s.pivot_field L x (detect h hn)
    fun _ => IntermediateField.subset_adjoin _ _ (mem_range_self _))
    _ (L.inv_mem (L.natCast_mem n)) (inv_mul_cancel₀ (by
      simpa using (map_ne_zero_iff _ (algebraMap k K).injective).mpr hn)) j

open scoped IntermediateField.algebraAdjoinAdjoin

theorem independent (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    [Algebra.IsAlgebraic (IntermediateField.adjoin k (range x)) K] :
    AlgebraicIndependent k (ratios b x) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin k (range (ratios b x))) K := by
    rw [s.field h hn]; infer_instance
  have := Algebra.IsAlgebraic.trans (Algebra.adjoin k (range (ratios b x)))
    (IntermediateField.adjoin k (range (ratios b x))) K
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite _ _
    h.cardinalMk_le_trdeg).1

end Spanning

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
