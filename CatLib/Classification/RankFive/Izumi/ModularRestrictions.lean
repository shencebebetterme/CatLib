/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:45:29 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Characters
public import CatLib.Classification.RankFive.Izumi.Quadratic
public import CatLib.FusionCategory.Center.RibbonGaloisSymmetry
public import CatLib.FusionCategory.Center.Verlinde
public import CatLib.FusionCategory.Dimension.CodegreeDNumber

/-! # Modular constraints on the equivariantized Izumi–Xu row -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Row
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

local notation "T" => table Model.izumiEquivariantization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "L" => SimpleClass (Center C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "S" => centerNormalizedS p (R)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "r" => restriction e

include h hp hs

theorem integral_entry (z y : L) {x : ℝ} (val : S y z = (x : ℂ)) :
    IsIntegral ℤ ((x * mass / size (r z) : ℝ) : ℂ) := by
  let : FusionCategory ℂ (Center C) := FusionCategory.ofExisting ℂ _
  have q := grothendieck_character_isIntegral (hopfLinkCharacter (R) z) (GrothendieckRing.of y.rep)
  rw [hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,
    simple_size h p hs hp,sMatrix_swap (R) z y] at q
  change (R).sMatrix ℂ y z / (D) = _ at val
  have eq := (div_eq_iff (sphericalGlobalDimension_ne_zero p hs)).mp val
  rw [pivotal_mass h p hp] at eq
  rw [eq] at q
  simpa only [Complex.ofReal_div,Complex.ofReal_mul] using q

variable (a b : SimpleClass (Center C))
    (ha : ∀ t : SimpleClass (Center C), centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs) a t =
      (left (restriction e t) : ℂ))
    (hb : ∀ t : SimpleClass (Center C), centerNormalizedS p (ribbonCenterOfSpherical ℂ p hs) b t =
      (right (restriction e t) : ℂ))
include ha hb

theorem restriction_mate (z : L) (hi : 0 < light (r z)) :
    ∃ t : L, light (r t) = light (r z) ∧ heavy (r t) + heavy (r z) = 2 * light (r z) ∧
      weight (r t) = weight (r z) ∧ difference (r t) = difference (r z) := by
  obtain ⟨σ,s⟩ := swap_heavy
  obtain ⟨π,ε,sign,move⟩ := centerNormalizedS_galois_permutation p hs (R)
    (centerBraidingTwist_induced p) σ
  refine ⟨π z,conjugate_row σ s _ _ hi (ε z) (sign z) ?_ ?_ ?_⟩
  · simpa only [vacuum_coordinate h p hs hp] using move z (fusionUnitClass ℂ)
  · simpa only [ha] using move z a
  · simpa only [hb] using move z b

theorem cubic_integral : ∃ n : ℕ, (n : ℝ) = ∑ z : L, cubic (r z) := by
  refine ⟨fusionMultiplicity ℂ a.rep b.rep a.rep,?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_natCast,center_verlinde p hs (R) (centerBraidingTwist_induced p),
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [ha,hb,simple_size h p hs hp,pivotal_mass h p hp]
  simp only [cubic,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.conj_ofReal,div_div_eq_mul_div]
  ring

omit h hp [Fintype (SimpleClass (Center C))] in
theorem symmetry (w : weight (r a) = 1) (v : weight (r b) = 1) :
    difference (r a) + difference (r b) = 0 := by
  have eq : S a b = S b a := congrArg (· / (D)) ((R).sMatrix_comm ℂ a b)
  rw [ha,hb] at eq
  have ee := Complex.ofReal_injective eq
  unfold left right at ee
  rw [w,v] at ee
  have z : (difference (r a) : ℝ) + difference (r b) = 0 := by linarith
  exact_mod_cast z

end CatLib.RankFive.Izumi
