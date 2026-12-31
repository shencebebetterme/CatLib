/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:02:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedSpecialization
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # The geometric subgroup of a rational function field in any characteristic -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


theorem stable_of_inert {g : RingAut N} (h : ∀ z ∈ W, W.valuation (g z-z) < 1)
    (z : N) : g z ∈ W ↔ z ∈ W := by
  refine ⟨fun a => ?_,fun t => ?_⟩
  · rw [← W.valuation_le_one_iff]
    by_contra! l
    have m : W.valuation z⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l
    have t := h z⁻¹ ((W.valuation_le_one_iff _).mp m.le)
    have u := (W.valuation.map_add _ _).trans_lt (max_lt t m)
    rw [sub_add_cancel,map_inv₀,map_inv₀] at u
    have v := (W.valuation_le_one_iff _).mpr a
    have ne := W.valuation.pos_iff.mpr ((map_ne_zero_iff g g.injective).mpr
      (W.valuation.pos_iff.mp (zero_lt_one.trans l)))
    exact u.not_ge ((one_le_inv₀ ne).mpr v)
  have u := (W.valuation.map_add _ _).trans (max_le (h z t).le
    ((W.valuation_le_one_iff _).mpr t))
  rwa [sub_add_cancel,W.valuation_le_one_iff] at u

namespace Rational

variable (k : Type) [Field k]

abbrev K := RatFunc k
abbrev Ω := AlgebraicClosure (K k)
abbrev coord : Ω k := algebraMap (K k) (Ω k) RatFunc.X
abbrev absolute := Gal(Ω k/K k)
abbrev canonical := (inferInstance : Algebra k (Ω k))

variable [A : Algebra k (Ω k)]

abbrev const := algebraicClosure k (Ω k)
abbrev Over := @IsScalarTower k (K k) (Ω k)
  (inferInstance : Algebra k (K k)).toSMul
  (inferInstance : Algebra (K k) (Ω k)).toSMul A.toSMul

omit A in
theorem canonical_over : @Over k _ (canonical k) := by
  unfold Over canonical
  infer_instance

variable [H : Over k]

abbrev geometric := Γ (const k) (coord k)

theorem coord_tr : Transcendental k (coord k) := by
  rintro ⟨p,n,e⟩
  let f := @IsScalarTower.toAlgHom k (K k) (Ω k) _ _ _ _ _ _ H
  apply RatFunc.transcendental_X (K := k)
  refine ⟨p,n,f.injective ?_⟩
  change f _ = f 0
  rw [map_zero,← Polynomial.aeval_algHom_apply]
  exact e

theorem tr : Transcendental (const k) (coord k) := by
  have : Algebra.IsAlgebraic k (const k) := algebraicClosure.isAlgebraic k _
  exact fun e => coord_tr k (IsAlgebraic.restrictScalars k e)

theorem generated (v : K k) : algebraMap (K k) (Ω k) v ∈ Base k (coord k) := by
  let f := @IsScalarTower.toAlgHom k (K k) (Ω k) _ _ _ _ _ _ H
  have h := IntermediateField.map_mono (f := f)
    (show (⊤ : IntermediateField k (K k)) ≤ IntermediateField.adjoin k {RatFunc.X}
      from RatFunc.adjoin_X.symm.le)
  have t := h (show f v ∈ (⊤ : IntermediateField k (K k)).map f from ⟨v,trivial,rfl⟩)
  rw [IntermediateField.adjoin_map,image_singleton] at t
  exact IntermediateField.adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_range_self (f := pt (coord k)) ())) t

theorem const_mem (v : K k) : algebraMap (K k) (Ω k) v ∈ Base (const k) (coord k) := by
  let T := Base (const k) (coord k)
  have h : Base k (coord k) ≤ T.restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨_,rfl⟩; exact adjoin (const k) (coord k))
  exact h (generated k v)

theorem algebraic : Algebra.IsAlgebraic (Base (const k) (coord k)) (Ω k) := by
  let T := Base (const k) (coord k)
  let _ := ((algebraMap (K k) (Ω k)).codRestrict T (const_mem k)).toAlgebra
  have : IsScalarTower (K k) T (Ω k) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := K k) T

omit H in
theorem closed : IsAlgClosed (const k) := (algebraicClosure.isAlgClosure k _).isAlgClosed

theorem galois [CharZero k] : IsGalois (Base (const k) (coord k)) (Ω k) := by
  let T := Base (const k) (coord k)
  have := algebraic k
  have : Algebra.IsSeparable T (Ω k) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal T (Ω k) := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x,IsAlgClosed.splits _⟩
  exact IsGalois.mk

variable {k}

def abs (α : RingAut (Ω k)) (a : α (coord k) = coord k)
    (c : ∀ d, α (algebraMap k (Ω k) d) = algebraMap k (Ω k) d) : absolute k :=
  AlgEquiv.ofRingEquiv (f := α) (fun v =>
    fixed_vars c (z := pt (coord k)) (fun _ => a) (generated k v))

variable (k)

def includeGeo : geometric k →* absolute k :=
  MonoidHom.mk' (fun g => AlgEquiv.ofRingEquiv (f := g.toRingEquiv)
    (fun v => g.commutes (⟨_,const_mem k v⟩ : Base (const k) (coord k)))) (fun _ _ => rfl)

theorem includeGeo_continuous : Continuous (includeGeo k) := by
  have := algebraic k
  exact krull_continuous _ fun y => Affine.generic_locally_constant (K := Base (const k) (coord k)) y

theorem includeGeo_injective : Injective (includeGeo k) :=
  fun _ _ e => AlgEquiv.ext fun z => DFunLike.congr_fun e z

theorem image (g : absolute k) : g ∈ (includeGeo k).range ↔
    ∀ c : const k, g c.val = c.val := by
  constructor
  · rintro ⟨a,rfl⟩ c
    exact fixes_scalar a c
  intro h
  have v : g (coord k) = coord k := g.commutes RatFunc.X
  let u : geometric k := AlgEquiv.ofRingEquiv (f := g.toRingEquiv)
    (fun x => fixed_vars (k := const k) (g := g.toRingEquiv) h (z := pt (coord k))
      (fun _ => v) x.2)
  exact ⟨u,AlgEquiv.ext fun _ => rfl⟩

theorem closed_embedding : Topology.IsClosedEmbedding (includeGeo k) := by
  have := algebraic k
  have : CompactSpace (geometric k) := geometric_compact
  have : T2Space (absolute k) := krullTopology_t2
  exact (includeGeo_continuous k).isClosedEmbedding (includeGeo_injective k)

omit A H in
theorem rational_over [B : Algebra ℚ (Ω ℚ)] : @Over ℚ _ B := by
  rw [Subsingleton.elim B (canonical ℚ)]
  exact canonical_over ℚ

end Rational

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
