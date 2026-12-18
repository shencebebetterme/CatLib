/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:01:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleMinor

/-! # Cancellation of column factors in a three-label obstruction

Choose a protected output once. The other output can then be
eliminated with the primitive row combination, dividing out any
common factor before applying the grading test.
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
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
variable {V : Set (SimpleClass C)} {l : ℕ}

theorem Triple.swap (h : Triple n x y z) : Triple n x z y :=
  ⟨h.zx,h.yx,h.yz.symm,by rw [h.orbit]; ext; simp [or_comm]⟩

/-- The last label is the column being cancelled. -/
def ColumnDivisor (n : ℕ) (x y z : I) (m : ℤ) : Prop :=
  ∃ a ∈ T (n+1), ∃ b ∈ T (n+1), ∃ c : ℤ, c ≠ 0 ∧ c ∣ product a x z ∧
    c ∣ product b x z ∧ minorTwo a b x y z ∣ c * (m * (g : ℤ))

theorem Triple.primitive (h : Triple (n+1) x y z) (out : x ∉ V)
    (hp : Protected V l ((g : ℤ) • single y)) {m : ℤ} (cert : ColumnDivisor n x y z m) :
    (l : ℤ) ∣ m := by
  obtain ⟨a,ha,b,hb,c,nc,⟨u,hu⟩,⟨v,hv⟩,w,hw⟩ := cert
  let r := v • product a x + (-u) • product b x
  have rel : Relation V r :=
    ((missing_product out a).smul v).add ((missing_product out b).smul (-u))
  have support (a : I) (ha : a ∈ T (n+1)) (j : I) (hj : j ∈ V) (ne : j ≠ y)
      (nj : j ≠ z) : product a x j = 0 := by
    by_contra nz
    have occ : (B).Occurs a x j := (Perron.occurs ..).mpr (by
      unfold product at nz
      unfold Perron.N
      exact_mod_cast nz)
    have hit : j ∈ piece C (n+1) x := ⟨a,ha,occ⟩
    rw [h.orbit] at hit
    rcases (show j = x ∨ j = y ∨ j = z from hit) with e|e|e
    · exact out (e ▸ hj)
    · exact ne e
    exact nj e
  have iso := rel.isolate (y := y) (by
    intro j hj ne
    by_cases nj : j = z
    · subst j
      simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu,hv]
      ring
    simp [r,support a ha j hj ne nj,support b hb j hj ne nj])
  have eq : m * (g : ℤ) = w * r y := by
    apply mul_left_cancel₀ nc
    rw [hw,minorTwo,hv,hu]
    simp only [r,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply hp
  rw [← mul_smul,eq,mul_smul]
  exact iso.smul w

theorem Test.triple_choice (t : Test V l) (out : x ∉ V) (h : Triple (n+1) x y z) :
    (y ∈ V ∧ ∀ m, ColumnDivisor n x y z m → (l : ℤ) ∣ m) ∨
    (z ∈ V ∧ ∀ m, ColumnDivisor n x z y m → (l : ℤ) ∣ m) := by
  obtain ⟨j,hj,hv,hp⟩ := t.meets n x
  rw [h.orbit] at hj
  rcases (show j = x ∨ j = y ∨ j = z from hj) with e|e|e
  · exact (out (e ▸ hv)).elim
  · subst j
    exact .inl ⟨hv,fun _ cert => h.primitive out hp cert⟩
  subst j
  exact .inr ⟨hv,fun _ cert => h.swap.primitive out hp cert⟩

theorem Triple.nonzero_columns (h : Triple (n+1) x y z)
    (p : PivotalStructure C) (hs : p.IsSpherical) (sep : normSeparated y z) :
    ∃ m : ℤ, m ≠ 0 ∧ ColumnDivisor n x y z m ∧ ColumnDivisor n x z y m := by
  have hy : y ∈ piece C (n+1) x := by rw [h.orbit]; simp
  obtain ⟨a,ha,ay⟩ := hy
  obtain ⟨b,hb,nz⟩ := h.extend p hs sep ay
  refine ⟨_,nz,⟨a,ha,b,hb,1,one_ne_zero,one_dvd _,one_dvd _,?_⟩,
    ⟨b,hb,a,ha,1,one_ne_zero,one_dvd _,one_dvd _,?_⟩⟩
  · rw [one_mul]; exact dvd_mul_right _ _
  rw [one_mul,show minorTwo b a x z y = minorTwo a b x y z by unfold minorTwo; ring]
  exact dvd_mul_right _ _

variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs in
theorem of_column_divisors (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (h : Triple (n+1) x y z)
    (left : ∀ q : ℕ, q.Prime → ∃ m, ColumnDivisor n x y z m ∧ ¬ (q : ℤ) ∣ m)
    (right : ∀ q : ℕ, q.Prime → ∃ m, ColumnDivisor n x z y m ∧ ¬ (q : ℤ) ∣ m) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨q,t⟩ := common_prime hw
  rcases t.triple_choice (fun h => h hx) h with ⟨_,dvd⟩|⟨_,dvd⟩
  · obtain ⟨m,cert,ne⟩ := left q t.prime
    exact ne (dvd m cert)
  obtain ⟨m,cert,ne⟩ := right q t.prime
  exact ne (dvd m cert)

end PrimeOrbit
end CatLib.Frobenius.Tower
