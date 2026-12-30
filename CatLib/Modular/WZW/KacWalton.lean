/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:31:26 +08:00
-/
module

public import CatLib.Modular.WZW.AllTypes
public import CatLib.Modular.WZW.CharacterEvaluation
public import CatLib.Modular.WZW.SecondLayerCharacter

/-! # The Kac–Walton formula at the WZW parameter

The formal tensor multiplicity is the coefficient at a strictly dominant
point in a Weyl numerator. The numerator is computed from the actual
integral weights of the first simple and the alternant of the second.
Its dominant support is bounded by the sum of the two levels. Evaluating
at any level and folding gives the fusion coefficients without a supplied
character decomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open LieTheory.Affine AlternatingFourier Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {t : DynkinType} {k : ℕ} (a b : Weight t k)
local notation "μ" => fun (i : a.alcoveModule.Index) =>
  t.dynkinCoordinates.symm (a.alcoveModule.p.degree i)
local notation "K" => t.level a.val + t.level b.val

/-- The numerator of the product of two classical Weyl characters. -/
def tensorNumerator : t.levelForm.lattice →₀ ℂ :=
  letI := a.alcoveFintype
  ∑ i, t.translatedSum ((μ) i) b.shifted

/-- The classical tensor coefficient, extracted before imposing affine
periods. The Weyl denominator has already been cleared. -/
def racah (d : Fin t.rank → ℕ) : ℂ :=
  a.tensorNumerator b (t.shiftWeight d)

private theorem orbit_level_bound (i : a.alcoveModule.Index) (w : t.WeylGroup) :
    t.signedLevel (t.dynkinCoordinates (t.onLattice w ((μ) i))) ≤ t.level a.val := by
  rw [← t.signedLevel_cast]
  exact (a.bound_orbit a.alcoveVector_highest a.alcoveModule_integral i w).1

private theorem tensor_level_bound (i : a.alcoveModule.Index) (w : t.WeylGroup) :
    t.signedLevel (t.dynkinCoordinates (t.onLattice w ((μ) i + b.shifted))) ≤
      ((K : ℕ) : ℤ) + t.signedLevel (t.dynkinCoordinates t.weylVector) := by
  have hadd (x y : t.levelForm.lattice) :
      t.onLattice w (x + y) = t.onLattice w x + t.onLattice w y :=
    Subtype.ext (map_add w.val _ _)
  obtain ⟨j,hj,_⟩ := b.top_index b.alcoveVector_highest
  have hb := b.orbit_level_bound j w
  simp only [hj] at hb
  rw [shifted_eq, hadd, hadd, t.coordinates_add, t.coordinates_add, map_add, map_add,
    ← add_assoc, Nat.cast_add]
  exact add_le_add (add_le_add (a.orbit_level_bound i w) hb) (t.rho_bounds w).1

private theorem tensor_fold (i : a.alcoveModule.Index) :
    let A := t.translatedSum 0 ((μ) i + b.shifted)
    A = ∑ d : Weight t (K), A d.shifted • t.translatedSum 0 d.shifted := by
  let z := (μ) i + b.shifted
  obtain ⟨w,hw,_,_⟩ := t.dominant_representative z
  dsimp only
  rw [t.translatedSum_onLattice w]
  by_cases h : ∀ j, 0 < t.dynkinCoordinates (t.onLattice w z) j
  · obtain ⟨d,hd⟩ := t.positive_to_label (t.onLattice w z) h (a.tensor_level_bound b i w)
    rw [hd]
    simp [Finsupp.smul_apply, DynkinType.translatedSum_shifted, ite_smul]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    have he := t.translatedSum_coordinate_zero _ j (le_antisymm (le_of_not_gt hj) (hw j))
    rw [he, smul_zero]
    simp

/-- Formal expansion in dominant alternants. Only the ordinary Weyl group
is used here, so this identity precedes specialization to the level torus. -/
theorem tensorNumerator_expansion :
    a.tensorNumerator b = ∑ d : Weight t (K), a.racah b d.val • t.translatedSum 0 d.shifted := by
  let := a.alcoveFintype
  unfold racah tensorNumerator
  rw [t.character_alternant k a.alcoveModule a.alcoveModule_integral]
  simp only [Finsupp.finsetSum_apply, Finset.sum_smul, DynkinType.shiftWeight_val]
  rw [Finset.sum_comm (s := Finset.univ (α := Weight t (K)))]
  exact Finset.sum_congr rfl fun i _ => a.tensor_fold b i

variable {l : ℕ}
local notation "E" => evalWeight t.levelForm.form (t.shiftedLevel l)
local notation "s" => weylScale (t.LevelGroup l) t.positiveCount

private theorem evaluate_translate (x : t.levelForm.lattice) (c : Weight t l) :
    s * E c.shifted (t.translatedSum x b.shifted) =
      t.phase l c x * (s * E c.shifted (t.translatedSum 0 b.shifted)) := by
  rw [mul_left_comm (t.phase l c x)]
  congr 1
  rw [DynkinType.translatedSum, DynkinType.translatedSum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [evalWeight, Finsupp.linearCombination_single, zero_add, smul_eq_mul]
  change _ * t.phase l c (x + ⟨_, t.levelForm.stable w b.shifted⟩) =
    _ * (_ * t.phase l c _)
  rw [t.phase_add, mul_left_comm]

/-- The formal Weyl identity for the actual simple can be evaluated on
the torus at a different level. -/
theorem character_change_level (c : Weight t l) :
    letI := a.alcoveFintype
    ∑ i, t.phase l c ((μ) i) = t.character l a.val c := by
  let := a.alcoveFintype
  rw [← t.shiftedRow_shiftWeight, DynkinType.shiftWeight_val, DynkinType.shiftedRow,
    eq_div_iff (t.normalizedS_vacuum_ne_zero l c), Finset.sum_mul]
  simp_rw [← t.eval_translatedSum l _ (vacuum t l) c, shifted_vacuum]
  have h := t.characters a
  unfold HasAlcoveCharacter DynkinType.HasWeylCharacter at h
  simp only [shifted_vacuum] at h
  rw [← Finset.mul_sum, ← map_sum, h]

/-- Decomposition of the product into classical characters on every
regular spectrum, also when the evaluation level is below either input. -/
theorem character_product (c : Weight t l) :
    t.character l a.val c * t.character l b.val c =
      ∑ d : Weight t (K), a.racah b d.val * t.character l d.val c := by
  let := a.alcoveFintype
  rw [← a.character_change_level c, ← t.shiftedRow_shiftWeight l b.val]
  simp_rw [← t.shiftedRow_shiftWeight l, DynkinType.shiftWeight_val, DynkinType.shiftedRow,
    ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_mul]
  simp_rw [← b.evaluate_translate, ← Finset.mul_sum, ← map_sum]
  change s * E c.shifted (a.tensorNumerator b) = _
  rw [a.tensorNumerator_expansion, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_smul, smul_eq_mul, mul_left_comm]

/-- Outside the sum of the two levels the classical multiplicity vanishes. -/
theorem racah_zero (d : Fin t.rank → ℕ) (hd : K < t.level d) :
    a.racah b d = 0 := by
  rw [racah, tensorNumerator_expansion, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  let y : Weight t (t.level d) := ⟨d, le_rfl⟩
  let z : Weight t (t.level d) := ⟨x.val, x.property.trans hd.le⟩
  have h : z ≠ y := fun e => hd.not_ge ((congrArg (fun u => t.level u.val) e).symm.le.trans
    x.property)
  rw [Finsupp.smul_apply]
  change _ • t.translatedSum 0 z.shifted y.shifted = _
  rw [t.translatedSum_shifted, ite_eq_right h, smul_zero]

/-- At the sum of the levels there are no affine cancellations. -/
theorem racah_eq_verlinde (d : Weight t (K)) :
    a.racah b d.val = t.verlinde (K)
      ⟨a.val, Nat.le_add_right _ _⟩ ⟨b.val, Nat.le_add_left _ _⟩ d := by
  let x : Weight t (K) := ⟨a.val, Nat.le_add_right _ _⟩
  let y : Weight t (K) := ⟨b.val, Nat.le_add_left _ _⟩
  have he : t.characterBasis (K) x * t.characterBasis (K) y =
      ∑ z : Weight t (K), a.racah b z.val • t.characterBasis (K) z := by
    funext c
    simp only [Pi.mul_apply, DynkinType.characterBasis_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact a.character_product b c
  rw [DynkinType.verlinde, he]
  simp [-DynkinType.characterBasis_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem racah_nat (d : Fin t.rank → ℕ) : ∃ m : ℕ, a.racah b d = (m : ℂ) := by
  rcases le_or_gt (t.level d) (K) with h|h
  · rw [a.racah_eq_verlinde b ⟨d,h⟩]
    exact t.verlinde_nat _ _ _ _
  · exact ⟨0, by rw [a.racah_zero b d h, Nat.cast_zero]⟩

/-- Multiplicities in the formal product of two Weyl characters. -/
def classicalMultiplicity (d : Fin t.rank → ℕ) : ℕ := (a.racah_nat b d).choose

@[simp] theorem cast_classicalMultiplicity (d : Fin t.rank → ℕ) :
    (a.classicalMultiplicity b d : ℂ) = a.racah b d := (a.racah_nat b d).choose_spec.symm

/-- The Racah–Speiser formula. Each weight is counted with its multiplicity
in the actual integral basis. Inverting the linear element relabels the
usual alternating sum by the elements carrying a translate to the target. -/
theorem classicalMultiplicity_eq (d : Fin t.rank → ℕ) :
    letI := a.alcoveFintype
    (a.classicalMultiplicity b d : ℤ) =
      ∑ w : t.WeylGroup, t.weylSign w *
        ((Finset.univ.filter fun i : a.alcoveModule.Index =>
          (μ) i = t.onLattice w⁻¹ (t.shiftWeight d) - b.shifted).card : ℤ) := by
  let := a.alcoveFintype
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_natCast, cast_classicalMultiplicity, racah, tensorNumerator,
    t.character_alternant k a.alcoveModule a.alcoveModule_integral,
    Finsupp.finsetSum_apply, Int.cast_sum]
  simp only [DynkinType.translatedSum, Finsupp.finsetSum_apply, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Int.cast_mul, DynkinType.cast_weylSign, Int.cast_natCast,
    ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : t.onLattice w ((μ) i + b.shifted) = t.shiftWeight d ↔
      (μ) i = t.onLattice w⁻¹ (t.shiftWeight d) - b.shifted := by
    rw [eq_sub_iff_add_eq]
    constructor
    · intro h
      rw [← h, ← t.onLattice_mul, inv_mul_cancel, t.onLattice_one]
    · intro h
      rw [h, ← t.onLattice_mul, mul_inv_cancel, t.onLattice_one]
  rw [Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact if_congr e rfl rfl

/-- Finite support of the classical tensor product, with an explicit bound. -/
theorem classicalMultiplicity_support :
    Function.support (a.classicalMultiplicity b) ⊆
      Set.range (Subtype.val : Weight t (K) → _) := by
  intro d hd
  refine ⟨⟨d,le_of_not_gt fun h => hd ?_⟩,rfl⟩
  apply Nat.cast_injective (R := ℂ)
  rw [cast_classicalMultiplicity, racah_zero _ _ _ h, Nat.cast_zero]

/-- The Kac–Walton formula at every WZW level. For each dominant
weight and linear Weyl element the translation is uniquely prescribed
by the two shifted endpoints, and its existence is `affineRelated`. -/
theorem kacWalton (c : Weight t k) :
    t.verlinde k a b c =
      ∑ d : Weight t (K), (a.classicalMultiplicity b d.val : ℂ) *
        ∑ w : t.WeylGroup, if t.affineRelated k w d.val c.val then
          sign (t.rootPairing ℝ) w else 0 := by
  let S := (Finset.univ : Finset (Weight t (K))).image Subtype.val
  rw [t.kacWalton k a b c S (a.classicalMultiplicity b)]
  · exact Finset.sum_image (Subtype.val_injective.injOn)
  · intro y
    unfold S
    rw [Finset.sum_image Subtype.val_injective.injOn]
    simp only [cast_classicalMultiplicity]
    exact a.character_product b y

end CatLib.WZW.Weight
