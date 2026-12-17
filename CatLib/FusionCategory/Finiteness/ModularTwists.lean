/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:04:36 +08:00
-/
module

public import CatLib.NumberTheory.GaloisPeriod
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.FusionCategory.Center.RibbonGaloisSymmetry
public import CatLib.FusionCategory.Center.BraidedPairLevel
public import CatLib.FusionCategory.Dimension.ExponentPrimes
public import CatLib.Modular.HopfSeparation

/-! # The twist spectrum at fixed modular rank

The twists in the center are permuted under squared Galois automorphisms.
For modular `C`, the center has rank `rank(C)²` and the same twist level.
Compare Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, §3. The divisor used here is elementary and intentionally coarse.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter MonoidalCategory
open scoped Classical
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The exponent of a spherical fusion category divides a number depending
only on the rank of its center. -/
theorem exponent_dvd_centerRankBound (p : PivotalStructure C) (hs : p.IsSpherical)
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] :
    frobeniusSchurExponent p hs ∣ galoisPeriodBound (Fintype.card (SimpleClass (Center C))) := by
  let u := ribbonCenterOfSpherical ℂ p hs
  have hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  apply period_dvd_galoisPeriodBound (twistScalar ℂ u) _ (ribbonTwistLevel_pos u)
    (ribbonTwistLevel_dvd_iff u)
  intro σ
  obtain ⟨π,_,_,_,move⟩ := centerHopf_galois_permutation p hs u hu σ
  exact ⟨π,fun i => centerSquaredTwistSymmetry p hs u hu σ i (π i) (move i)⟩

variable [BraidedCategory C] (r : RibbonStructure C)

/-- The exact modular twist level divides `(3^m − 1)(2^m − 1)` for `m = 2(rank²)!`. -/
theorem ribbonTwistLevel_dvd_rankBound (hm : r.IsModular ℂ) :
    ribbonTwistLevel r ∣ galoisPeriodBound (Fintype.card (SimpleClass C) ^ 2) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let p := r.toBraidingTwist.toPivotal
  let hs := r.isSpherical
  let u := ribbonCenterOfSpherical ℂ p hs
  have hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  let sep := hopfLinkCharacter_injective_of_isModular r hm
  have rank := Fintype.card_congr (braidedPairEquiv r p hs sep u hu)
  have e : frobeniusSchurExponent p hs = ribbonTwistLevel r :=
    braidedPairTwistLevel r p (fun _ => rfl) sep u hu hs
  rw [Fintype.card_prod,← pow_two] at rank
  rw [rank,← e]
  exact exponent_dvd_centerRankBound p hs

/-- A finite search space for the diagonal entries of `T` at rank `n`. -/
def modularTwistVectors (n : ℕ) : Set (Fin n → ℂ) :=
  Set.range fun v : Fin n → rootsOfUnity (galoisPeriodBound (n^2)) ℂ =>
    fun i => ((v i : ℂˣ) : ℂ)

theorem modularTwistVectors_finite (n : ℕ) : (modularTwistVectors n).Finite := by
  let : NeZero (galoisPeriodBound (n^2)) := ⟨(galoisPeriodBound_pos _).ne'⟩
  exact Set.finite_range _

/-- Every labeling of a modular category gives a vector in the same finite set. -/
theorem twistVector_mem (hm : r.IsModular ℂ) {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    (fun i => twistScalar ℂ r (e i)) ∈ modularTwistVectors n := by
  have h := ribbonTwistLevel_dvd_rankBound r hm
  rw [← Fintype.card_congr e,Fintype.card_fin,ribbonTwistLevel_dvd_iff] at h
  let : NeZero (galoisPeriodBound (n^2)) := ⟨(galoisPeriodBound_pos _).ne'⟩
  exact ⟨fun i => rootsOfUnity.mkOfPowEq _ (h (e i)),rfl⟩

end CatLib
