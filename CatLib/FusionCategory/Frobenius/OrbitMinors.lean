/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:01:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JointObstruction
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Determinant tests for arbitrary orbits

A common prime must divide the orders of all protected vectors.
The adjugate computes explicit multiples in the relation lattice.
In an orbit through a killed label we may omit that column entirely.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "J" => SimpleClass (Center C)
local notation "N" => fusionMultiplicity ℂ
local notation "F" => restrictionCoeff ℂ (Center.forget C)
variable {R : Type} [CommRing R] [Finite R]
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
namespace PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}

theorem Relation.sum {ι : Type*} (S : Finset ι) (r : ι → I → ℤ)
    (hr : ∀ i ∈ S, Relation V (r i)) : Relation V (∑ i ∈ S, r i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Relation.zero (V := V))
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact Relation.add (hr i (mem_insert_self ..)) (ih fun j hj => hr j (mem_insert_of_mem hj))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No injectivity assumption on the chosen labels is needed. -/
theorem isolate_minor (e : ι → I) (r : ι → I → ℤ)
    (hr : ∀ i, Relation V (r i))
    (support : ∀ i j, j ∈ V → r i j ≠ 0 → j ∈ Set.range e)
    (b : ι) :
    Relation V ((Matrix.of (fun i j => r i (e j))).det • single (e b)) := by
  let A := Matrix.of (fun i j => r i (e j))
  let z : I → ℤ := ∑ i, A.adjugate b i • r i
  have hz : Relation V z := Relation.sum _ _ fun i _ => (hr i).smul _
  have val (j : ι) : z (e j) = if b = j then A.det else 0 := by
    have eq := congrArg (fun M : Matrix ι ι ℤ => M b j) (Matrix.adjugate_mul A)
    simp only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero] at eq
    simpa only [z,A,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq
  have uniq (j : I) (hj : j ∈ V) (ne : j ≠ e b) : z j = 0 := by
    by_cases m : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := m
      exact (val k).trans (ite_eq_right (fun eq => ne (congrArg e eq.symm)))
    rw [show z = ∑ i, A.adjugate b i • r i from rfl,Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    have zero : r i j = 0 := Classical.byContradiction fun h => m (support i j hj h)
    rw [Pi.smul_apply,zero,smul_zero]
  have rel := hz.isolate uniq
  rwa [val,ite_eq_left rfl] at rel

/-- Every orbit uses the same prime even if the chosen minors have
different sizes and use different relations. -/
theorem Test.minor (t : Test V l) (n : ℕ) (x : I) (e : ι → I) (r : ι → I → ℤ)
    (hr : ∀ i, Relation V (r i))
    (cover : ∀ j ∈ piece C (n+1) x, j ∈ V → j ∈ Set.range e)
    (support : ∀ i j, j ∈ V → r i j ≠ 0 → j ∈ Set.range e)
    {m : ℤ} (div : (Matrix.of (fun i j => r i (e j))).det ∣ m * (g : ℤ)) :
    (l : ℤ) ∣ m := by
  obtain ⟨y,hy,hv,hp⟩ := t.meets n x
  obtain ⟨b,rfl⟩ := cover y hy hv
  obtain ⟨a,eq⟩ := div
  apply hp
  rw [← mul_smul,eq,mul_comm,mul_smul]
  exact Relation.smul a (isolate_minor e r hr support b)

/-- A minor of products with the target simple. Its columns must cover
one positive-stage orbit apart from the target itself. The orbit can be
chosen separately at each prime. -/
def Minor (x : I) (m : ℤ) : Prop :=
  ∃ (n : ℕ) (y : I) (k : ℕ) (e a : Fin k → I),
    (∀ j ∈ piece C (n+1) y, j ≠ x → j ∈ Set.range e) ∧
    (∀ i j, (B).Occurs (a i) x j → j ≠ x → j ∈ Set.range e) ∧
    (Matrix.of (fun i j => product (a i) x (e j))).det ∣ m * (g : ℤ)

theorem Test.dvd_minor (t : Test V l) {x : I} (hx : x ∉ V) {m : ℤ}
    (hm : Minor x m) : (l : ℤ) ∣ m := by
  obtain ⟨n,y,k,e,a,cover,support,div⟩ := hm
  apply t.minor n y e (fun i => product (a i) x) (fun i => missing_product hx _) _ _ div
  · exact fun j hj h => cover j hj (fun eq => hx (eq ▸ h))
  · intro i j h nz
    apply support i j _ (fun eq => hx (eq ▸ h))
    rw [Perron.occurs]
    unfold product at nz
    unfold Perron.N
    exact_mod_cast nz

end PrimeOrbit

variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs in
theorem of_orbit_minors (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (cover : ∀ l : ℕ, l.Prime → ∃ m, PrimeOrbit.Minor x m ∧ ¬ (l : ℤ) ∣ m) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨l,t⟩ := PrimeOrbit.common_prime hw
  obtain ⟨m,hm,ne⟩ := cover l t.prime
  exact ne (t.dvd_minor (x := x) (fun h => h hx) hm)

include hs in
theorem of_coprime_minors (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    {a b : ℤ} (ha : PrimeOrbit.Minor x a) (hb : PrimeOrbit.Minor x b) (cop : IsCoprime a b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_orbit_minors p hs s x
  intro l hl
  by_cases h : (l : ℤ) ∣ a
  · exact ⟨b,hb,fun e => (Nat.prime_iff_prime_int.mp hl).not_isUnit (cop.isUnit_of_dvd' h e)⟩
  exact ⟨a,ha,h⟩

end CatLib.Frobenius.Tower
