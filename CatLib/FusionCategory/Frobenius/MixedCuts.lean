/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:14:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitColumns

/-! # Excluding cuts of arbitrary orbits by mixed products -/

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

namespace SignedElimination

/-- For a fixed excluded input, the prime divides any column entry
that is isolated among the survivors of this orbit. -/
theorem PrimeTest.isolated {V : Set I} {l : ℕ} (test : PrimeTest V l)
    {n : ℕ} {x y a : I} {F : I → I → ℤ}
    (hf : Cross.Intertwiner n F) (ha : a ∈ piece C n x) (out : a ∉ V)
    (hy : y ∈ piece C n x ∩ V)
    (only : ∀ i ∈ piece C n x ∩ V, i ≠ y → F i a = 0) : (l : ℤ) ∣ F y a := by
  have r := Row.column hf ha out
  have h := r.isolate (y := y) (by
    intro j hj ne
    split
    · next hit => exact only j ⟨hit,hj⟩ ne
    · rfl)
  rw [ite_eq_left hy.1] at h
  exact test.row _ hy.2 _ h

theorem PrimeTest.mixed_content {V : Set I} {l : ℕ} (test : PrimeTest V l)
    {n : ℕ} {x y a : I} (ha : a ∈ piece C n x) (out : a ∉ V)
    (hy : y ∈ piece C n x ∩ V) (only : ∀ i ∈ piece C n x, i ∈ V → i = y) :
    (l : ℤ) ∣ PairBlock.signedContent y a :=
  test.row _ hy.2 _ (Row.mixed ha out hy.1 only)

/-- The same prime survives after absorption by the index of any other orbit. -/
theorem PrimeTest.mixed_index {V : Set I} {l : ℕ} (test : PrimeTest V l)
    {n : ℕ} {x y a : I} (ha : a ∈ piece C n x) (out : a ∉ V)
    (hy : y ∈ piece C n x) (only : ∀ i ∈ piece C n x, i ∈ V → i = y)
    (m : ℕ) (z : I) (t : ℤ)
    (dv : PairBlock.signedContent y a ^ 2 ∣ t * k x n * k z m) :
    (l : ℤ) ∣ t := by
  refine test.cert t ⟨n,m,x,z,?_⟩
  rintro i ⟨hi,vi⟩
  rw [only i hi vi]
  exact ⟨_,dv,Row.mixed ha out hy only⟩

/-- One may choose a different cut witness for each prime. The
right multiplier may lie anywhere in the ambient category. -/
theorem of_mixed_cuts (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x w : I) (n : ℕ)
    (cuts : ∀ U : Set I, U.Nonempty → U ⊆ piece C n w ∩ bad C x →
      ∀ l : ℕ, l.Prime → ∃ a ∈ piece C n w, a ∉ U ∧ ∃ z : I, ∃ y ∈ U,
        ¬ (l : ℤ) ∣ M (δ y) a z ∧ ∀ i ∈ U, i ≠ y → M (δ i) a z = 0) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,sub,l,prime,_,obs,_,test⟩ := simultaneous s x fail
  obtain ⟨j,hj,vj⟩ := (obs n).meets w
  obtain ⟨a,ha,out,z,y,hy,miss,only⟩ := cuts (piece C n w ∩ V) ⟨j,hj,vj⟩
    (fun _ h => ⟨h.1,sub h.2⟩) l prime
  rw [signed_transpose] at miss
  apply miss
  exact test.isolated (F := fun t j => M t z j) (Cross.right_intertwiner n z) ha (fun h => out ⟨ha,h⟩) hy
    (fun i hi ne => by simpa only [signed_transpose] using only i hi ne)

/-- If only y might have a nonintegral ratio, pool the contents of
all products y* a with a in the rest of the orbit. -/
theorem of_mixed_content (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x w y z : I) (n m : ℕ)
    (only : ∀ i ∈ piece C n w, i ≠ y → IsIntegral ℤ (d i / d x))
    (clear : (univ.gcd (fun a : {i // i ∈ piece C n w ∧ i ≠ y} =>
      PairBlock.signedContent y a.val))^2 ∣ (k w n : ℤ) * k z m) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,sub,l,prime,_,_,_,test⟩ := simultaneous s x fail
  have uniq (i : I) (hi : i ∈ piece C n w) (vi : i ∈ V) : i = y :=
    Classical.byContradiction fun e => sub vi (only i hi e)
  apply (Nat.prime_iff_prime_int.mp prime).not_isUnit
  apply isUnit_of_dvd_one
  apply test.cert
  refine ⟨n,m,w,z,?_⟩
  rintro i ⟨hi,vi⟩
  obtain rfl := uniq i hi vi
  rw [one_mul]
  exact ⟨_,clear,Row.gcd _ fun a =>
    Row.mixed a.property.1 (fun h => a.property.2 (uniq _ a.property.1 h)) hi uniq⟩

/-- A criterion in ordinary fusion multiplicities alone. Every nonempty
part of the orbit avoiding x must be separable at one label by a
multiplicity-one constituent of a mixed product. -/
theorem of_unit_cuts (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (n : ℕ)
    (cuts : ∀ U : Set I, U.Nonempty → U ⊆ piece C n x → x ∉ U →
      ∃ a ∈ piece C n x, a ∉ U ∧ ∃ z : I, ∃ y ∈ U,
        fusionMultiplicity ℂ (δ y).rep a.rep z.rep = 1 ∧
        ∀ i ∈ U, i ≠ y → fusionMultiplicity ℂ (δ i).rep a.rep z.rep = 0) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_mixed_cuts s x x n
  intro U nonempty sub l prime
  have out : x ∉ U := by
    intro hx
    apply (sub hx).2
    rw [div_self ((signed_weights C).nonzero x)]
    exact isIntegral_one
  obtain ⟨a,ha,absent,z,y,hy,one,rest⟩ := cuts U nonempty (fun _ h => (sub h).1) out
  refine ⟨a,ha,absent,z,y,hy,?_,?_⟩
  · have h := signedCoefficient_bounds C (δ y) a z
    rw [one,abs_le,Int.ModEq] at h
    have e : M (δ y) a z = 1 ∨ M (δ y) a z = -1 := by omega
    have nd : ¬ (l : ℤ) ∣ 1 := fun dv =>
      (Nat.prime_iff_prime_int.mp prime).not_isUnit (isUnit_of_dvd_one dv)
    rcases e with e | e <;> simpa only [e,dvd_neg] using nd
  intro i hi ne
  have h := (signedCoefficient_bounds C (δ i) a z).1
  rw [rest i hi ne,abs_le] at h
  omega

end SignedElimination
end CatLib.Frobenius.Tower
