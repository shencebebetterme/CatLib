/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:35:59 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FusionHull

/-! # When the inclusion has integral coefficients

The coefficients used in the proof of Liu–Palcoux–Wu, Proposition 6.4,
are ratios of square roots of point masses. They are all integers
exactly when the function algebra is a coordinate ideal.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open FunctionBlocks Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {S : Submodule ℂ (I → ℂ)}

namespace IsFusionSubalgebra
variable (h : P.IsFusionSubalgebra S)
local notation "E" => decode h.mul
local notation "Q" => h.restrict

def IntegralInclusion : Prop :=
  ∀ j : Index S, ∀ i : I, ∃ z : ℤ, P.atomBasis.repr ((Q).atom j).val i = (z : ℂ)

theorem block_projection (j : Index S) : IsStarProjection (E (point j)) := by
  refine ⟨?_,?_⟩
  · rw [IsIdempotentElem,← decode_mul,(point_projection j).isIdempotentElem.eq]
  rw [IsSelfAdjoint,← h.lift_star,point_star]

theorem block_measure (j : Index S) :
    P.size (E (point j)) = (Q).measure j := by
  apply Complex.ofReal_injective
  rw [P.projection_integral (h.block_projection _),(Q).measure_integral]
  rfl

theorem inclusion_coefficient (j : Index S) (i : I) :
    P.atomBasis.repr ((Q).atom j).val i =
      (E (point j)) i * ((P.weight i / (Q).weight j : ℝ) : ℂ) := by
  have e : ((Q).atom j).val = ((Q).weight j : ℂ)⁻¹ • P.fourier (E (point j)) := rfl
  rw [P.atomBasis_coord,e,map_smul,LinearEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_div]
  ring

theorem point_mem_of_integral (a : h.IntegralInclusion) (i : I) (n : i ∈ active S) :
    point i ∈ S := by
  let j := block S (show eval S i ≠ 0 from n)
  have c : E (point j) i = 1 := by rw [decode_eval h.mul _ n]; exact point_self j
  obtain ⟨z,hz⟩ := a j i
  rw [h.inclusion_coefficient,c,one_mul,← Complex.ofReal_intCast,Complex.ofReal_inj] at hz
  have q : 0 < (z : ℝ) := hz ▸ div_pos (P.weight_pos i) ((Q).weight_pos j)
  have q' : 1 ≤ z := Int.add_one_le_of_lt (by exact_mod_cast q : 0 < z)
  have w : (Q).weight j ≤ P.weight i := by
    rw [← one_le_div ((Q).weight_pos j),hz]
    exact_mod_cast q'
  have l := h.block_projection j
  have k : Function.support (point i) ⊆ Function.support (E (point j)) := by
    rw [support_point]
    exact Set.singleton_subset_iff.mpr (show E (point j) i ≠ 0 by rw [c]; exact one_ne_zero)
  have eq : point i = E (point j) := by
    apply P.eq_of_lpNorm_one (point_nonneg _)
      ((projection_le_iff (point_projection _) l).mpr k)
    rw [← P.size_projection (point_projection _),← P.size_projection l]
    refine le_antisymm (P.size_mono k) ?_
    rw [h.block_measure,P.size_point,measure,measure]
    exact pow_le_pow_left₀ ((Q).weight_pos _).le w _
  rw [eq]
  exact decode_mem _ _

theorem lift_point (a : S = coordinateIdeal (active S)) (j : Index S) :
    E (point j) = point (rep S j) := by
  have d : rep S j ∈ active S := by
    change eval S (rep S j) ≠ 0
    rw [rep_eval]; exact j.property.2
  let x : S := ⟨point (rep S j),coordinate_iff_points.mp a _ d⟩
  have n : Function.Injective (rep S) := by
    intro i k e
    exact Subtype.ext (by rw [← rep_eval S i,← rep_eval S k,e])
  have v : encode S x = point j := by
    ext1 k
    change point (rep S j) (rep S k) = _
    simp only [point_apply,n.eq_iff]
  rw [← v,decode_encode]

theorem atom_inclusion (a : S = coordinateIdeal (active S)) (j : Index S) :
    ((Q).atom j).val = P.atom (rep S j) := by
  have t := h.block_measure j
  rw [h.lift_point a,P.size_point,measure,measure] at t
  have u := (sq_eq_sq₀ (P.weight_pos _).le ((Q).weight_pos _).le).mp t
  change ((Q).weight j : ℂ)⁻¹ • P.fourier (E (point j)) = _
  rw [h.lift_point a,← u]
  rfl

theorem integral_iff : h.IntegralInclusion ↔ S = coordinateIdeal (active S) := by
  refine ⟨fun a => coordinate_iff_points.mpr (h.point_mem_of_integral a),?_⟩
  intro a j i
  rw [h.atom_inclusion a,← P.atomBasis_apply,Module.Basis.repr_self_apply]
  split
  · exact ⟨1,by simp⟩
  exact ⟨0,by simp⟩

theorem hull_iff :
    P.Biprojection (indicator (active S)) ↔ (Q).weights.Multiplicative := by
  rw [h.closed_active.indicator_biprojection,h.closed_active.restrict.multiplicative_iff_square,
    (Q).multiplicative_iff_square]
  have u : (h.closed_active.restrict.fourier 1).val = ((Q).fourier 1).val := by
    rw [h.closed_active.restrict_fourier,extend_one,h.restrict_fourier,h.lift_one]
  refine exists_congr fun c => ?_
  constructor
  · intro e
    apply Subtype.ext
    change ((Q).fourier 1).val * ((Q).fourier 1).val = c • ((Q).fourier 1).val
    rw [← u]
    exact congrArg Subtype.val e
  intro e
  apply Subtype.ext
  change (h.closed_active.restrict.fourier 1).val * (h.closed_active.restrict.fourier 1).val =
    c • (h.closed_active.restrict.fourier 1).val
  rw [u]
  exact congrArg Subtype.val e

theorem weights_multiplicative (m : P.weights.Multiplicative) :
    (Q).weights.Multiplicative := h.hull_iff.mp (h.hull_biprojection m)

/-- Exact recovery criterion with arbitrary weights on the ambient pair. -/
theorem range_iff :
    (∃ b, P.Biprojection b ∧ S = coordinateIdeal (Function.support b)) ↔
      h.IntegralInclusion ∧ (Q).weights.Multiplicative := by
  rw [h.recovered_iff,h.integral_iff,h.hull_iff]

theorem range_iff_integral (m : P.weights.Multiplicative) :
    (∃ b, P.Biprojection b ∧ S = coordinateIdeal (Function.support b)) ↔ h.IntegralInclusion := by
  rw [h.range_iff,and_iff_left (h.weights_multiplicative m)]

end IsFusionSubalgebra

/-- Proposition 6.4 with precisely the integrality used in its proof,
and the corresponding bijection of Theorem 6.5. -/
def integralSubalgebraEquiv (m : P.weights.Multiplicative) :
    {T : P.FusionSubalgebras // T.property.IntegralInclusion} ≃ {b // P.Biprojection b} where
  toFun T := toBiprojection m T.val
  invFun b := ⟨fromBiprojection b,by
    apply (fromBiprojection b).property.integral_iff.mpr
    exact (recover_subalgebra m _).mp (congrArg fromBiprojection (retract_biprojection m b))⟩
  left_inv T := Subtype.ext ((recover_subalgebra m _).mpr
    (T.val.property.integral_iff.mp T.property))
  right_inv := retract_biprojection m

end CatLib.FusionBialgebra
