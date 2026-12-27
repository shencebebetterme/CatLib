/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Homotopy.Radial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Nullhomotopies of sphere maps from vanishing homotopy groups

We use the quotient of a cube by its boundary to pass from a generalized loop
to a sphere map, including descent of homotopies.
-/

open Set Metric
open scoped unitInterval Topology

namespace SphereCollapse

variable {k : ℕ}

/-- The vector of `ℝ^(k+1)` with first coordinate `a` and remaining coordinates `v`. -/
noncomputable def vec (a : ℝ) (v : Fin k → ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.cons a v : Fin (k + 1) → ℝ)

/-- The first coordinate of `vec a v` is `a`. -/
@[simp]
theorem vec_zero (a : ℝ) (v : Fin k → ℝ) : vec a v 0 = a := rfl

/-- The remaining coordinates of `vec a v` are those of `v`. -/
@[simp]
theorem vec_succ (a : ℝ) (v : Fin k → ℝ) (i : Fin k) : vec a v i.succ = v i := rfl

/-- The squared norm of a vector of `ℝ^(k+1)` in terms of its coordinates. -/
theorem norm_sq_vec (a : ℝ) (v : Fin k → ℝ) : ‖vec a v‖ ^ 2 = a ^ 2 + ∑ i, v i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp

/-- Every vector of `ℝ^(k+1)` is given by its first coordinate and the remaining ones. -/
theorem vec_eta (y : EuclideanSpace ℝ (Fin (k + 1))) : vec (y 0) (fun i => y i.succ) = y := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- Scalar multiplication acts coordinatewise on `vec a v`. -/
theorem smul_vec (c a : ℝ) (v : Fin k → ℝ) : c • vec a v = vec (c * a) (fun i => c * v i) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- A vector of `ℝ^(k+1)` determines its first coordinate and the remaining ones. -/
theorem vec_injective {a a' : ℝ} {v v' : Fin k → ℝ} (h : vec a v = vec a' v') :
    a = a' ∧ v = v' := by
  refine ⟨?_, funext fun i => ?_⟩
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin (k + 1)) => y 0) h
  · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin (k + 1)) => y i.succ) h

/-- The vector `vec a v` depends continuously on `a` and `v`. -/
theorem continuous_vec {α : Type*} [TopologicalSpace α] {a : α → ℝ} {v : α → Fin k → ℝ}
    (ha : Continuous a) (hv : Continuous v) : Continuous fun x => vec (a x) (v x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa using ha
  · exact (continuous_apply i).comp hv

/-- The denominator in the formula for the collapse map is positive. -/
theorem denom_pos (w : Fin k → ℝ) : 0 < ∑ i, w i ^ 2 + (1 - ‖w‖) ^ 2 := by
  have h1 : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ (1 - ‖w‖) ^ 2 := sq_nonneg _
  rcases h1.eq_or_lt with h | h
  · have hw : w = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i)).1 h.symm i
        (Finset.mem_univ i)
      simpa using this
    rw [hw]
    simp
  · linarith

/-- The collapse map in centred coordinates: a point `w` of the cube `[-1, 1]^k` at distance
`m = 1 - ‖w‖` from the boundary is sent to the image of `w / m` under the inverse stereographic
projection from the north pole; the whole boundary goes to the north pole. -/
noncomputable def sph (w : Fin k → ℝ) : EuclideanSpace ℝ (Fin (k + 1)) :=
  (∑ i, w i ^ 2 + (1 - ‖w‖) ^ 2)⁻¹ •
    vec (∑ i, w i ^ 2 - (1 - ‖w‖) ^ 2) (fun i => 2 * (1 - ‖w‖) * w i)

/-- The collapse map takes its values in the unit sphere. -/
theorem norm_sph (w : Fin k → ℝ) : ‖sph w‖ = 1 := by
  have hD := denom_pos w
  have h : ‖sph w‖ ^ 2 = 1 := by
    rw [sph, norm_smul, mul_pow, norm_sq_vec, Real.norm_eq_abs, sq_abs]
    have : ∑ i, (2 * (1 - ‖w‖) * w i) ^ 2 = 4 * (1 - ‖w‖) ^ 2 * ∑ i, w i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    field_simp
    ring
  have h0 : 0 ≤ ‖sph w‖ := norm_nonneg _
  nlinarith

/-- The collapse map is continuous. -/
theorem continuous_sph : Continuous (sph : (Fin k → ℝ) → EuclideanSpace ℝ (Fin (k + 1))) := by
  have hs : Continuous fun w : Fin k → ℝ => ∑ i, w i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).pow 2)
  have hm : Continuous fun w : Fin k → ℝ => (1 - ‖w‖) := continuous_const.sub continuous_norm
  have hv : Continuous fun w : Fin k → ℝ => fun i => 2 * (1 - ‖w‖) * w i :=
    continuous_pi fun i => (continuous_const.mul hm).mul (continuous_apply i)
  exact ((hs.add (hm.pow 2)).inv₀ fun w => (denom_pos w).ne').smul
    (continuous_vec (hs.sub (hm.pow 2)) hv)

/-- The boundary of the cube is sent to the north pole. -/
theorem sph_of_norm_eq_one {w : Fin k → ℝ} (h : ‖w‖ = 1) : sph w = vec 1 0 := by
  have hD := denom_pos w
  rw [h] at hD
  have hD' : ∑ i, w i ^ 2 ≠ 0 := by
    intro h0
    rw [h0] at hD
    simp at hD
  rw [sph, h, smul_vec]
  simp [hD']
  rfl

/-- The collapse map is injective away from the boundary of the cube. -/
theorem eq_of_sph_eq {w w' : Fin k → ℝ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (h : sph w = sph w') :
    (‖w‖ = 1 ∧ ‖w'‖ = 1) ∨ w = w' := by
  have hD : 0 < ∑ i, w i ^ 2 + (1 - ‖w‖) ^ 2 := denom_pos w
  have hD' : 0 < ∑ i, w' i ^ 2 + (1 - ‖w'‖) ^ 2 := denom_pos w'
  have hm0 : 0 ≤ 1 - ‖w‖ := sub_nonneg.2 hw
  have hm0' : 0 ≤ 1 - ‖w'‖ := sub_nonneg.2 hw'
  rw [sph, sph, smul_vec, smul_vec] at h
  obtain ⟨h1, h2⟩ := vec_injective h
  generalize ∑ i, w i ^ 2 = s at *
  generalize ∑ i, w' i ^ 2 = s' at *
  generalize hm : 1 - ‖w‖ = m at *
  generalize hm' : 1 - ‖w'‖ = m' at *
  have e1 : m' ^ 2 * s = m ^ 2 * s' := by
    field_simp at h1
    nlinarith
  by_cases hmz : m = 0
  · left
    rw [hmz] at e1 hD
    have hs : s ≠ 0 := by
      intro h0
      rw [h0] at hD
      simp at hD
    have hmz' : m' = 0 := by
      have : m' ^ 2 = 0 := by
        rcases mul_eq_zero.1 (e1.trans (by ring)) with h | h
        · exact h
        · exact absurd h hs
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    constructor <;> linarith
  by_cases hmz' : m' = 0
  · exfalso
    rw [hmz'] at e1 hD'
    have : m ^ 2 * s' = 0 := by rw [← e1]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact hmz (pow_eq_zero_iff two_ne_zero |>.1 h)
    · rw [h] at hD'
      simp at hD'
  right
  have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmz)
  have hmpos' : 0 < m' := lt_of_le_of_ne hm0' (Ne.symm hmz')
  have hDD : (s' + m' ^ 2) * m ^ 2 = m' ^ 2 * (s + m ^ 2) := by nlinarith
  have e2 : m' • w = m • w' := by
    funext i
    have h3 := congrFun h2 i
    beta_reduce at h3
    field_simp at h3
    have h4 : m' ^ 2 * (s + m ^ 2) * w i = m * m' * (s + m ^ 2) * w' i := by
      have h41 : m' ^ 2 * (s + m ^ 2) * w i = m * (m * w i * (s' + m' ^ 2)) := by
        rw [← hDD]
        ring
      rw [h41, h3]
      ring
    have h5 : m' * (s + m ^ 2) * (m' * w i - m * w' i) = 0 := by nlinarith
    have h6 : m' * (s + m ^ 2) ≠ 0 := (mul_pos hmpos' hD).ne'
    have h7 := (mul_eq_zero.1 h5).resolve_left h6
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have e3 : m' * ‖w‖ = m * ‖w'‖ := by
    have := congrArg norm e2
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hm0', Real.norm_of_nonneg hm0] at this
  have e4 : m' = m := by
    have h8 : ‖w‖ = 1 - m := by linarith
    have h9 : ‖w'‖ = 1 - m' := by linarith
    rw [h8, h9] at e3
    nlinarith
  rw [e4] at e2
  exact smul_right_injective _ hmz e2

/-- Every point of the unit sphere other than the north pole is the image under the collapse map
of a point in the interior of the cube. -/
theorem exists_sph_eq (y : EuclideanSpace ℝ (Fin (k + 1))) (hy : ‖y‖ = 1) (hk : y 0 ≠ 1) :
    ∃ w : Fin k → ℝ, ‖w‖ < 1 ∧ sph w = y := by
  have hyv : vec (y 0) (fun i => y i.succ) = y := vec_eta y
  have hn : y 0 ^ 2 + ∑ i : Fin k, (fun i : Fin k => y i.succ) i ^ 2 = 1 := by
    rw [← norm_sq_vec, hyv, hy]
    norm_num
  generalize y 0 = c at *
  generalize (fun i : Fin k => y i.succ) = v at *
  have hv0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : c < 1 := lt_of_le_of_ne (by nlinarith) hk
  have hc' : 0 < 1 - c := sub_pos.2 hc
  have hP : 0 ≤ ‖(1 - c)⁻¹ • v‖ := norm_nonneg _
  have hP1 : 0 < 1 + ‖(1 - c)⁻¹ • v‖ := by linarith
  generalize hPdef : (1 - c)⁻¹ • v = P at *
  have hnorm : ‖(1 + ‖P‖)⁻¹ • P‖ = (1 + ‖P‖)⁻¹ * ‖P‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hP1.le)]
  have hm : 1 - ‖(1 + ‖P‖)⁻¹ • P‖ = (1 + ‖P‖)⁻¹ := by
    rw [hnorm]
    field_simp
    ring
  have hmpos : 0 < (1 + ‖P‖)⁻¹ := inv_pos.2 hP1
  refine ⟨(1 + ‖P‖)⁻¹ • P, by linarith, ?_⟩
  rw [sph, hm, ← hyv, smul_vec]
  have hPi : ∀ i, ((1 + ‖P‖)⁻¹ • P) i = (1 + ‖P‖)⁻¹ * (1 - c)⁻¹ * v i := by
    intro i
    rw [← hPdef]
    simp [mul_assoc]
  have h1c : 1 - c ^ 2 = ∑ i, v i ^ 2 := by linarith
  have hsum : ∑ i, ((1 + ‖P‖)⁻¹ • P) i ^ 2 =
      ((1 + ‖P‖)⁻¹ * (1 - c)⁻¹) ^ 2 * (1 - c ^ 2) := by
    rw [h1c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hPi]; ring
  rw [hsum]
  generalize (1 + ‖P‖)⁻¹ = m at *
  have hc0 : 1 - c ≠ 0 := hc'.ne'
  have hden : (m * (1 - c)⁻¹) ^ 2 * (1 - c ^ 2) + m ^ 2 = 2 * m ^ 2 * (1 - c)⁻¹ := by
    field_simp
    ring
  have hnum : (m * (1 - c)⁻¹) ^ 2 * (1 - c ^ 2) - m ^ 2 = 2 * c * m ^ 2 * (1 - c)⁻¹ := by
    field_simp
    ring
  rw [hden, hnum]
  congr 1
  · field_simp
  · funext i
    rw [hPi]
    field_simp

/-! ### The cube in centred coordinates -/

open Cube.Relative

theorem centred_injective : Function.Injective (centred : (Fin k → I) → Fin k → ℝ) := by
  intro u u' h
  funext i
  have := congrFun h i
  simp only [centred] at this
  exact Subtype.ext (by linarith)

/-- Every vector of sup norm at most one gives the centred coordinates of a point of the
cube. -/
theorem exists_centred_eq {w : Fin k → ℝ} (hw : ‖w‖ ≤ 1) : ∃ u : Fin k → I, centred u = w := by
  have hi : ∀ i, |w i| ≤ 1 := fun i => by
    have := (norm_le_pi_norm w i).trans hw
    rwa [Real.norm_eq_abs] at this
  refine ⟨fun i => ⟨(w i + 1) / 2, ?_, ?_⟩, ?_⟩
  · linarith [(abs_le.1 (hi i)).1]
  · linarith [(abs_le.1 (hi i)).2]
  · funext i
    simp only [centred]
    ring

/-! ### The collapse map as a generalized loop -/

/-- The north pole of the unit sphere of `ℝ^(k+1)`. -/
noncomputable def northPole (k : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The vector with coordinates `(1, 0, …, 0)` is the first vector of the standard basis. -/
theorem vec_one_zero : vec 1 (0 : Fin k → ℝ) = EuclideanSpace.single 0 1 := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp [Fin.succ_ne_zero]

/-- The collapse map from the cube `I^k` onto the sphere `S^k`, which sends the boundary of the
cube to the north pole and is injective on the interior, as a generalized loop. -/
noncomputable def collapse (k : ℕ) :
    GenLoop (Fin k) (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (northPole k) :=
  ⟨⟨fun u => ⟨sph (centred u), by rw [mem_sphere_zero_iff_norm]; exact norm_sph _⟩,
      Continuous.subtype_mk (continuous_sph.comp (continuous_centred k)) _⟩,
    fun u hu => Subtype.ext
      ((sph_of_norm_eq_one ((mem_boundary_iff u).1 hu)).trans vec_one_zero)⟩

/-- The collapse map identifies two points only if both lie on the boundary of the cube. -/
theorem eq_of_collapse_eq {u u' : Fin k → I} (h : collapse k u = collapse k u') :
    (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u' := by
  have h' : sph (centred u) = sph (centred u') := congrArg Subtype.val h
  rcases eq_of_sph_eq (norm_centred_le u) (norm_centred_le u') h' with ⟨h1, h2⟩ | h1
  · exact Or.inl ⟨(mem_boundary_iff u).2 h1, (mem_boundary_iff u').2 h2⟩
  · exact Or.inr (centred_injective h1)

/-- The collapse map of a cube of positive dimension is onto the sphere. -/
theorem collapse_surjective (hk : 0 < k) (y : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ∃ u : Fin k → I, collapse k u = y := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  by_cases h0 : (y : EuclideanSpace ℝ (Fin (k + 1))) 0 = 1
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    refine ⟨fun _ => 0, ((collapse k).2 _ ⟨⟨0, hk⟩, Or.inl rfl⟩).trans (Subtype.ext ?_)⟩
    have hn := norm_sq_vec ((y : EuclideanSpace ℝ (Fin (k + 1))) 0)
      (fun i => (y : EuclideanSpace ℝ (Fin (k + 1))) i.succ)
    rw [vec_eta, hy, h0] at hn
    have hz : ∑ i : Fin k, (y : EuclideanSpace ℝ (Fin (k + 1))) i.succ ^ 2 = 0 := by linarith
    have hz' : (fun i : Fin k => (y : EuclideanSpace ℝ (Fin (k + 1))) i.succ) = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hz i (Finset.mem_univ i)
      simpa using this
    change EuclideanSpace.single 0 1 = (y : EuclideanSpace ℝ (Fin (k + 1)))
    rw [← vec_eta (y : EuclideanSpace ℝ (Fin (k + 1))), h0, hz', vec_one_zero]
  · obtain ⟨w, hw, hwy⟩ := exists_sph_eq _ hy h0
    obtain ⟨u, rfl⟩ := exists_centred_eq hw.le
    exact ⟨u, Subtype.ext hwy⟩

end SphereCollapse

open SphereCollapse in
/-- A map of the `k`-sphere, `k ≥ 1`, into a space `X` that is not null-homotopic gives a
non-trivial `k`-th homotopy group of `X` at the image of the north pole: composed with the
collapse map it is a generalized loop, and a homotopy from this loop to the constant loop relative
to the boundary of the cube descends to a null-homotopy of the map. -/
theorem EuclideanSpace.not_subsingleton_homotopyGroup_of_not_nullhomotopic {k : ℕ} (hk : 0 < k)
    {X : Type*} [TopologicalSpace X]
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) (hg : ¬ g.Nullhomotopic) :
    ¬ Subsingleton (HomotopyGroup (Fin k) X (g (northPole k))) := by
  intro h
  let p : GenLoop (Fin k) X (g (northPole k)) :=
    ⟨g.comp (collapse k).val, fun u hu => congrArg g ((collapse k).property u hu)⟩
  obtain ⟨H⟩ : GenLoop.Homotopic p GenLoop.const :=
    Quotient.exact (h.elim ⟦p⟧ ⟦GenLoop.const⟧)
  apply hg
  let Q : C(I × (Fin k → I), I × sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun p => (p.1, collapse k p.2),
      continuous_fst.prodMk ((collapse k).1.continuous.comp continuous_snd)⟩
  have hQs : Function.Surjective Q := by
    rintro ⟨t, y⟩
    obtain ⟨u, hu⟩ := collapse_surjective hk y
    exact ⟨(t, u), Prod.ext rfl hu⟩
  have hQ : Topology.IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hQs
  have hfac : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, u⟩ ⟨t', u'⟩ hp
    have ht : t = t' := congrArg Prod.fst hp
    have hu : collapse k u = collapse k u' := congrArg Prod.snd hp
    subst ht
    rcases eq_of_collapse_eq hu with ⟨hb, hb'⟩ | rfl
    · exact (H.eq_fst t hb).trans ((congrArg g hu).trans (H.eq_fst t hb').symm)
    · rfl
  have hK : ∀ t u, hQ.lift H.toContinuousMap hfac (t, collapse k u) = H (t, u) := fun t u =>
    congrArg (fun f : C(I × (Fin k → I), X) => f (t, u)) (hQ.lift_comp H.toContinuousMap hfac)
  refine ⟨g (northPole k), ⟨⟨hQ.lift H.toContinuousMap hfac, fun y => ?_, fun y => ?_⟩⟩⟩
  · obtain ⟨u, rfl⟩ := collapse_surjective hk y
    exact (hK 0 u).trans (H.apply_zero u)
  · obtain ⟨u, rfl⟩ := collapse_surjective hk y
    exact (hK 1 u).trans (H.apply_one u)
