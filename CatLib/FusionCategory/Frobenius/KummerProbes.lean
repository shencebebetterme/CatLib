/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:53:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OpenRatios

/-! # Inertia on roots of the defining forms along a probe -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement Arrangement.Diagonal

variable {k K A : Type} [Field k] [Field K] [Algebra k K] [Fintype A]
    {m n : ℕ} {a y : A → Kˣ} {i : Choice A} {S : Subring K}

open Filter IntermediateField

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra k E]
    {V : ValuationSubring E} {t : E} {G : Filter (PartialMap K E)}
    {x : Fin n → k} {w : Flag k (values a) i n}

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem Line.fixes_scalar (h : Line k F V t) (g : Gal(E/F)) (c : k) :
    g (algebraMap k E c) = algebraMap k E c := by
  obtain ⟨a,e⟩ := h.base c
  rw [← e,g.commutes]

theorem Line.fixes_root (h : Line k F V t) (pos : 0 < m) {z : E} (nz : z ≠ 0)
    (rat : z ^ m ∈ (algebraMap F E).fieldRange)
    (reg : (∀ i, x i ≠ 0) → V.valuation (z ^ m) = 1) (g : stabilizing F V) :
    (g.val ^ level x m) z = z := by
  have gn := (map_ne_zero_iff _ g.val.injective).mpr nz
  have fixed : g.val z ^ m = z^m := by
    rw [← map_pow]
    obtain ⟨r,e⟩ := rat
    rw [← e,g.val.commutes]
  obtain ⟨c,e⟩ := root_ratio (k := k) pos (Units.mk0 _ gn) (Units.mk0 _ nz) fixed
  change g.val z = algebraMap k E c * z at e
  unfold level
  split_ifs with tor
  · have v := reg tor
    rw [map_pow] at v
    have e1 : V.valuation z ^ m = 1 ^ m := v.trans (one_pow m).symm
    have val := (pow_left_inj₀ zero_le zero_le pos.ne').mp e1
    have small := g.property.2 z ((V.valuation_le_one_iff _).mp val.le)
    rw [pow_one]
    by_contra ne
    have nc : c - 1 ≠ 0 := sub_ne_zero.mpr fun hc => ne (by rw [e,hc,map_one,one_mul])
    rw [e,← sub_one_mul,← map_one (algebraMap k E),← map_sub,map_mul,h.constant nc,val,
      one_mul] at small
    exact lt_irrefl _ small
  have iter (d : ℕ) : (g.val^d) z = algebraMap k E c ^ d * z := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,h.fixes_scalar,e,
        ← mul_assoc,pow_succ]
  rw [e,mul_pow] at fixed
  have u := mul_right_cancel₀ (pow_ne_zero m nz) (fixed.trans (one_mul _).symm)
  rw [iter,u,one_mul]

theorem specialized_roots (line : Line k F V t) (pos : 0 < m) (one : ∃ d, a d = 1)
    (root : ∀ d, y d ^ m = a d) (g : Generic G)
    (fit : ∀ᶠ f in G, Fits F V m x (values (w.coord y)) (w.rooted y) f) (b : A) :
    ∀ᶠ f in G, ∀ σ : stabilizing F V,
      (σ.val ^ level x m) (f.val (y b).val) = f.val (y b).val := by
  let r : fieldOf k a := ⟨(a b).val,subset_adjoin _ _ (mem_range_self (f := values a) b)⟩
  have u : ∀ᶠ f in G, (∀ i, x i ≠ 0) → V.valuation (f.val (a b).val) = 1 := by
    by_cases h : ∀ i, x i ≠ 0
    · exact (forms_regular one root g fit h).mono fun _ e _ => e b
    exact Eventually.of_forall fun _ e => (h e).elim
  filter_upwards [u,g (y b).val,g.nz (y b).ne_zero,rational_base line one root g fit r]
    with f reg mem nz rat
  have eq : f.val (y b).val ^ m = f.val (a b).val := by
    rw [← f.pow mem,← Units.val_pow_eq_pow_val,root]
  apply line.fixes_root pos nz
  · rw [eq]; exact rat
  rw [eq]
  exact reg

end Axis

end CatLib.Frobenius.External.Companion.Specialization
