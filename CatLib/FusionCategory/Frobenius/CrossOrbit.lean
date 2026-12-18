/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:52:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossAverages

/-! # Left and right orbit intersections divide the squared global dimension

The two stages may be chosen independently. The intersection through an
arbitrary label supplies one factor, the double orbit the other.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ

/-- Simultaneous membership in a left orbit and a right orbit. -/
def overlap (n m : ℕ) (i : I) : Set I :=
  {j | j ∈ piece C n i ∧ δ j ∈ piece C m (δ i)}

/-- First act on the left at depth n, then on the right at depth m. -/
def doubleOrbit (n m : ℕ) (i : I) : Set I :=
  {j | ∃ t ∈ piece C n i, δ j ∈ piece C m (δ t)}

theorem overlap_self (n m : ℕ) (i : I) : i ∈ overlap n m i :=
  ⟨(piece_eq_iff ..).mp rfl,(piece_eq_iff ..).mp rfl⟩

theorem overlap_mass (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (n m : ℕ) (i : I) :
    categoricalDimOfIso ℂ s ^ 2 =
      (k i n : ℂ) * (k (δ i) m : ℂ) * mass d (overlap n m i) * mass d (doubleOrbit n m i) := by
  have left (j : I) : categoricalDimOfIso ℂ s =
      (Cross.idx n j : ℂ) * mass d {t | piece C n t = piece C n j} := by
    simp only [piece_eq_iff,Set.ofPred_mem_eq]
    exact index_weight s j n
  have right (j : I) : categoricalDimOfIso ℂ s =
      (Cross.rightIdx m j : ℂ) * mass d {t | Cross.dualPiece m t = Cross.dualPiece m j} := by
    rw [index_weight s (δ j) m]
    congr 1
    symm
    apply sum_equiv (fusionDualClass_involutive (C := C) ℂ).toPerm
    · intro t
      simp [Cross.dualPiece,piece_eq_iff]
    intro t _
    exact congrArg (· ^ 2) (simpleDimension_dual C t).symm
  have h := Cross.formula d (piece C n) (Cross.dualPiece m) (Cross.idx n) (Cross.rightIdx m)
    (categoricalDimOfIso_ne_zero ℂ s) left right (Cross.commute n m) i
  simpa only [Cross.cell,Cross.block,Cross.dualPiece,Cross.idx,Cross.rightIdx,piece_eq_iff,
    overlap,doubleOrbit] using h

theorem of_overlap (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (n m : ℕ) (y : I)
    (clear : ∀ j ∈ overlap n m y, IsIntegral ℤ (d j / d x)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  have first : IsIntegral ℤ (mass d (overlap n m y) / d x ^ 2) := by
    rw [mass,sum_div]
    apply IsIntegral.sum
    intro j hj
    rw [← div_pow]
    exact (clear j (mem_filter.mp hj).2).pow 2
  have last : IsIntegral ℤ (mass d (doubleOrbit n m y)) :=
    IsIntegral.sum _ fun j _ => (dim_integral C j).pow 2
  rw [overlap_mass s n m y,norm_eq C s,mul_div_right_comm,mul_div_assoc]
  exact (((isIntegral_natCast _).mul (isIntegral_natCast _)).mul first).mul last

/-- Only the common labels have to pass the norm ratio test. The two
orbits through y can each contain further unrestricted labels. -/
theorem of_overlap_norm (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (n m : ℕ) (y : I)
    (clear : ∀ j ∈ piece C n y, δ j ∈ piece C m (δ y) →
      IsIntegral ℤ (squaredNormOfIso ℂ (s j) / squaredNormOfIso ℂ (s x))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_overlap s x n m y
  intro j hj
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [div_pow,← norm_eq C s,← norm_eq C s]
  exact clear j hj.1 hj.2

theorem of_isolated_overlap (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (n m : ℕ)
    (alone : ∀ j ∈ piece C n x, δ j ∈ piece C m (δ x) → j = x) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_overlap s x n m x
  intro j hj
  rw [alone j hj.1 hj.2,div_self ((signed_weights C).nonzero x)]
  exact isIntegral_one

theorem overlap_bad (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (n m : ℕ) (y : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ j ∈ overlap n m y, j ∈ bad C x := by
  by_contra h
  exact fail (of_overlap s x n m y fun j hj => Classical.byContradiction fun e => h ⟨j,hj,e⟩)

/-- The other member of a failing pair lies in every right orbit through x.
The two depths are independent. -/
theorem pair_right (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (pair : piece C n x = {x,y})
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    (m : ℕ) : δ y ∈ piece C m (δ x) := by
  obtain ⟨j,⟨h,g⟩,bad⟩ := overlap_bad s x n m x fail
  rw [pair] at h
  rcases (show j = x ∨ j = y from h) with rfl|rfl
  · exact (bad (by rw [div_self ((signed_weights C).nonzero j)]; exact isIntegral_one)).elim
  exact g

theorem pair_dual (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (pair : piece C n x = {x,y}) (sd : δ x = x)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    δ y = y := by
  have h := pair_right s pair fail n
  rw [sd,pair] at h
  exact (show δ y = x ∨ δ y = y from h).elim
    (fun e => e.trans ((fusionDualClass_involutive (C := C) ℂ).injective (sd.trans e.symm))) id

end CatLib.Frobenius.Tower
