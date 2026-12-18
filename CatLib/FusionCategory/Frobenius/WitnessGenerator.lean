/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:09:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WitnessSpectrum
public import CatLib.FusionCategory.Frobenius.TwistTranslation

/-! # Protected twists over an odd tensor generator -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
local notation "rib" => ribbonCenterOfSpherical ℂ p hs
local notation "Z" => twistScalar ℂ (rib)
local notation "q" => generalizedIndicator p (rib) (centerBraidingTwist_induced p)
open PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}

omit [IsFusionCategory ℂ (Center C)] [Fintype J] in
theorem RowWitness.occurs {x : I} {j : J} (h : RowWitness V l (single x) j) (prime : l.Prime) :
    R x j ≠ 0 := by
  intro e
  have z : inductionEntry (single x) j = 0 := by
    simp [inductionEntry,single,Pi.single_apply,ite_mul,e]
  have dv := h.1 1 (by rw [z,zero_smul,one_smul]; exact Relation.zero)
  exact (Nat.prime_iff_prime_int.mp prime).not_isUnit (isUnit_of_dvd_one dv)

theorem witness_subset (x : I) (V : Set I) (prime : l.Prime) :
    witnessSpectrum p hs V l (single x) ⊆ spectrum p hs x := by
  intro z hz
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hb).2).occurs prime⟩,rfl⟩

theorem witness_neg (x : I) (gen : IsTensorGenerator x.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (prime : l.Prime) {z : ℂ} (hz : z ∈ witnessSpectrum p hs V l (single x)) :
    -z ∈ witnessSpectrum p hs V l (single x) := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  have w := (mem_filter.mp hb).2
  obtain ⟨d,mult,eq⟩ := (paired_row p hs x (generator_nontrivial x gen two) two b
    (w.occurs prime)).2
  refine mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
  have rows : row d = row b := funext fun i => congrArg Nat.cast (mult i)
  simpa only [RowWitness,inductionEntry,rows,mult] using w

theorem RelationDivisorTest.exhausts_four (h : RelationDivisorTest p V l)
    (test : Test V l) (x : I) (out : x ∉ V) (sd : x.rep ≅ x.repᘁ)
    (four : (spectrum p hs x).card = 4) :
    witnessSpectrum p hs V l (single x) = spectrum p hs x := by
  exact eq_of_subset_of_card_le (witness_subset p hs x V test.prime)
    (by rw [four]; exact h.missing_four p hs test x out sd)

end CatLib.Frobenius.Tower
