/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:52:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProjectedIdeal

/-! # Projected minors and divisibility

A missing label gives a common prime for every subcategory
projector tested against the same lower and upper support bounds.
Rows may be drawn from different subcategories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
variable {V U L : Set (SimpleClass C)} {l : ℕ}

/-- Only the unit column is compulsory. All other columns can be
omitted if the rows do not use them or the support excludes them. -/
def ProjectedMinor (L U : Set I) (m : ℤ) : Prop :=
  ∃ (n : ℕ) (e : Fin n → I) (r : Fin n → I → ℤ), Function.Injective e ∧
    fusionUnitClass ℂ ∈ Set.range e ∧ (∀ i, ProjectedIdeal L U (r i)) ∧
    (∀ i a, a ∈ U → r i a ≠ 0 → a ∈ Set.range e) ∧
    (Matrix.of fun i j => r i (e j)).det ∣ m

theorem Test.projected_minor (t : Test V l) (field : Residue.ProjectedField V l)
    (lower : L ⊆ V) (upper : V ⊆ U) {m : ℤ} (cert : ProjectedMinor L U m) : (l : ℤ) ∣ m := by
  obtain ⟨n,e,r,inj,unit,rows,supp,div⟩ := cert
  obtain ⟨F,f,fin,ch,χ,c,h⟩ := field
  let v (a : I) := if a ∈ Set.range e then χ a else 0
  apply dvd_trans _ div
  refine det_dvd e inj r v ⟨fusionUnitClass ℂ,by simp only [v,ite_eq_left unit,c.unit]⟩
    (fun a nz => Classical.byContradiction fun out => nz (ite_eq_right out)) ?_
  intro i
  refine (sum_congr rfl (s₁ := univ) (g := fun a => (r i a : F) * χ a) ?_).trans
    (t.projected_zero c h lower upper _ (rows i))
  intro a _
  by_cases mem : a ∈ Set.range e
  · rw [show v a = χ a from ite_eq_left mem]
  by_cases va : a ∈ V
  · have z : r i a = 0 := Classical.byContradiction fun nz => mem (supp i a (upper va) nz)
    simp [z]
  simp [v,c.zero a va]

/-- Both parameters can be chosen without knowing the eventual support.
The lower bound may include any labels already proved divisible. -/
def Certified (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) : Set I :=
  {i | IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i))}

def ActorCertificate (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I) (m : ℤ) : Prop :=
  Certificate x m ∨ ∃ L U : Set I, L ⊆ Certified s ∧ bad C x ⊆ U ∧ ProjectedMinor L U m

theorem Test.actor_certificate (t : Test V l) (field : Residue.ProjectedField V l)
    {s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep} {Q : Submodule ℤ ℂ} (k : ReductionKernel s V Q)
    {x : I} (out : x ∉ V) {m : ℤ} (cert : ActorCertificate s x m) : (l : ℤ) ∣ m := by
  rcases cert with old|⟨L,U,lower,upper,h⟩
  · exact t.dvd_certificate out old
  have keep : Certified s ⊆ V := fun i hi => Classical.byContradiction fun miss => k.miss miss hi
  exact t.projected_minor field (lower.trans keep) ((k.separates x out).trans upper) h

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

theorem of_coprime_actors (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    {m n : ℤ} (a : ActorCertificate s x m) (b : ActorCertificate s x n) (cop : IsCoprime m n) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,joint,_,field,Q,k⟩ := Residue.projected_joint p hs s x fail
  have dvd {z : ℤ} := joint.prime.actor_certificate field k out (m := z)
  exact (Nat.prime_iff_prime_int.mp joint.prime.prime).not_isUnit
    (cop.isUnit_of_dvd' (dvd a) (dvd b))

theorem of_projected_degrees (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    {m : ℤ} (a : ActorCertificate s x m)
    (exclude : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ m →
      ∃ L U : Set I, L ⊆ Certified s ∧ bad C x ⊆ U ∧ ¬ DegreeSequence U l (ProjectedIdeal L U)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,joint,_,field,Q,k⟩ := Residue.projected_joint p hs s x fail
  obtain ⟨L,U,lower,upper,no⟩ := exclude l joint.prime.prime (joint.prime.actor_certificate field k out a)
  have keep : Certified s ⊆ V := fun i hi => Classical.byContradiction fun miss => k.miss miss hi
  exact no (joint.prime.projected_degrees field (lower.trans keep) ((k.separates x out).trans upper))

end PrimeOrbit
end CatLib.Frobenius.Tower
