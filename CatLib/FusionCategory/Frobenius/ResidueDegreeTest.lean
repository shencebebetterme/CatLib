/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:39:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidueTower

/-! # A simultaneous test on the ordinary fusion table modulo a prime

One may keep extra columns. In particular deleting only the target
label gives a test independent of the unknown residue support.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.PrimeOrbit
open CategoryTheory MonoidalCategory FusionCenter Finset Module IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "T" n => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ) ((n)+1)
local notation "N" => fusionMultiplicity ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K]

/-- The indices start at the first adjoint subcategory. -/
def DegreeSequence (U : Set I) (l : ℕ)
    (P : (I → ℤ) → Prop := fun _ => False) : Prop :=
  ∃ (_ : Fact l.Prime) (k : ℕ → ℕ), ∀ n,
    0 < k n ∧ k (n+1) ∣ k n ∧ k n ∣ k (n+1) * 2 ∧ (l = 2 → k n = k (n+1)) ∧
    ∀ V : Set I, U ⊆ V → ∀ x : I,
      k n + finrank (ZMod l) (boundarySpace l V n x (k n) P) ≤ (survivors V n x).card

theorem Test.degree_sequence_of (t : Test V l) [Finite K] [CharP K l] {χ : I → K}
    (hχ : ResidueCharacter V χ) {P : (I → ℤ) → Prop}
    (null : ∀ r, P r → value χ r = 0) : DegreeSequence V l P := by
  let hp : Fact l.Prime := ⟨t.prime⟩
  let := ZMod.algebra K l
  refine ⟨hp,fun n => finrank (ZMod l) (actorField l χ n),fun n => ?_⟩
  obtain ⟨down,up,two⟩ := actor_tower (l := l) hχ n
  exact ⟨finrank_pos,down,up,two,fun _ sub x => t.field_rank_of hχ null sub n x⟩

theorem Test.degree_sequence (t : Test V l) : DegreeSequence V l := by
  obtain ⟨L,field,fin,ch,χ,hχ⟩ := t.shared
  exact t.degree_sequence_of hχ (P := fun _ => False) (fun _ h => h.elim)

theorem DegreeSequence.mono {U : Set I} {P : (I → ℤ) → Prop}
    (h : DegreeSequence V l P) (incl : V ⊆ U) :
    DegreeSequence U l P := by
  obtain ⟨hp,k,test⟩ := h
  refine ⟨hp,k,fun n => ?_⟩
  obtain ⟨pos,down,up,two,rank⟩ := test n
  exact ⟨pos,down,up,two,fun _ sub => rank _ (incl.trans sub)⟩

/-- One integer certificate limits the prime search. For each remaining
prime, failure of the degree test after deleting only x suffices. -/
theorem of_certificate_rank (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    {z : ℤ} (cert : Certificate x z)
    (exclude : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ z → ¬ DegreeSequence {i | i ≠ x} l) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨l,t⟩ := common_prime hw
  have out : x ∉ {i | w i ≠ 0} := fun nz => nz hx
  apply exclude l t.prime (t.dvd_certificate out cert)
  exact t.degree_sequence.mono (fun i hi eq => out (eq ▸ hi))

/-- A finite list of degree candidates at a chosen stage. Use one
orbit to bound the list and possibly different orbits to reject its
entries. Only the target column is omitted. -/
theorem of_stage_ranks (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    {z : ℤ} (cert : Certificate x z)
    (exclude : ∀ l : ℕ, ∀ [Fact l.Prime], (l : ℤ) ∣ z →
      ∃ n : ℕ, ∃ y : I, ∀ k : ℕ, 0 < k → k ≤ (survivors {i | i ≠ x} n y).card →
        ∃ u : I, (survivors {i | i ≠ x} n u).card <
          k + finrank (ZMod l) (boundarySpace l {i | i ≠ x} n u k)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_certificate_rank p hs s x cert
  rintro l _ dvd ⟨hp,k,seq⟩
  obtain ⟨n,y,kill⟩ := exclude l dvd
  obtain ⟨pos,_,_,_,rank⟩ := seq n
  have bound := rank _ (Set.Subset.refl _) y
  obtain ⟨u,lt⟩ := kill (k n) pos ((Nat.le_add_right _ _).trans bound)
  exact lt.not_ge (rank _ (Set.Subset.refl _) u)

end CatLib.Frobenius.Tower.PrimeOrbit
