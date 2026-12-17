/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 02:33:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedMatrices

/-! # Integral tensor coordinates after a valued field extension

For finitely many mixed tensors, integral contractions produce a single
change of bases over a common extension. The valuation ring cuts out
exactly the original unit ball on the ground field. This version neither
asserts finite degree of the extension nor restricts its valuation rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Reynolds
open PlacePermutation
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v s
variable {K : Type u} [Field K] {w : AbsoluteValue K ℝ≥0}

/-- Keeping one nonzero small element a nonunit is enough to recover
the whole unit ball of a real-valued field. -/
theorem unit_ball {L : Type*} [Field L] (e : K →+* L) (V : ValuationSubring L)
    (hv : ∀ c : K, w c ≤ 1 → e c ∈ V) {t : K} (ht : t ≠ 0)
    (hn : e t ∈ V.nonunits) (c : K) : e c ∈ V ↔ w c ≤ 1 := by
  refine ⟨fun hc => ?_, hv c⟩
  by_contra! h
  have hz : c ≠ 0 := by rintro rfl; simp at h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (w t)⁻¹ h
  have hsmall : w (t⁻¹ / c ^ m) ≤ 1 := by
    rw [map_div₀, map_inv₀, map_pow, div_le_iff₀ (pow_pos (w.pos hz) _), one_mul]
    exact hm.le
  have hmem := V.toSubring.mul_mem (hv _ hsmall) (V.toSubring.pow_mem hc m)
  rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hz), map_inv₀] at hmem
  exact ((V.mem_nonunits_iff_or.mp hn).resolve_left ((map_eq_zero_iff e e.injective).not.mpr ht)) hmem

variable {I : Type v} [Fintype I] {S : Type s} [Fintype S] [CharZero K]
    {d : I → ℕ} {p q : S → I → ℕ}

/-- Valuation-ring version of Lemma 5.3, over any characteristic-zero
field with a non-Archimedean absolute value of positive residue characteristic. -/
theorem integral_basis_extension (hw : IsNonarchimedean w) {l : ℕ} (hl : l.Prime)
    (hwl : w l < 1) {x : Entry d p q → K} (hx : Contractions w x) :
    ∃ (L : Type (max u v)) (_ : Field L) (e : K →+* L) (V : ValuationSubring L)
      (g : GroupTuple d L), (∀ c, e c ∈ V ↔ w c ≤ 1) ∧
        ∀ z, act p q g (e ∘ x) z ∈ V := by
  let y (g : GroupTuple d K) := act p q g x
  let R := orbitRing hw y
  let t : R := ⟨fun _ => (l : K), orbit_const hw y hwl.le⟩
  have hl0 : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have ht : ¬ IsUnit t := by
    rw [isUnit_iff_exists_inv]
    rintro ⟨b, hb⟩
    have he : b.val = fun _ => (l : K)⁻¹ := by
      funext g
      exact eq_inv_of_mul_eq_one_right (congrFun (congrArg Subtype.val hb) g)
    have hm : (fun _ => (l : K)⁻¹) ∈ R := he ▸ b.property
    have hw' := (orbit_constants hw hl hwl hx _).mp hm
    rw [map_inv₀] at hw'
    exact (one_lt_inv₀ (w.pos hl0) |>.mpr hwl).not_ge hw'
  obtain ⟨L, _, φ, V, hV, hn⟩ := valued_specialization R t ht
  refine ⟨L, inferInstance, scalar φ, V, specializeGroup φ id,
    unit_ball (w := w) (scalar φ) V (fun c hc => hV _ (orbit_const hw y hc)) hl0 hn, ?_⟩
  intro z
  rw [← specialize_act φ id x]
  exact hV _ (orbit_entry hw y z)

end CatLib.Frobenius.Reynolds
