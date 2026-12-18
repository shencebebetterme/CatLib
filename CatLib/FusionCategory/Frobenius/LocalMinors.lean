/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:18:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitMatching

/-! # Exclusion by restrictions from subcategory centers

For any central simple over any stage, at least one constituent survives
even with its restriction multiplicity and the grading factor attached.
A different matrix can be used to eliminate each candidate constituent.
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
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable (S : ClosedSimpleClasses ℂ C)
namespace PrimeOrbit
variable {V : Set (SimpleClass C)} {l : ℕ}

/-- A minor isolating just one output, with the target removed.
The remaining columns only need to cover the other outputs of its rows. -/
def Isolates (x y : I) (z : ℤ) : Prop :=
  ∃ (k : ℕ) (e a : Fin k → I), y ∈ Set.range e ∧
    (∀ b j, (B).Occurs (a b) x j → j ≠ x → j ∈ Set.range e) ∧
    (Matrix.of (fun i j => product (a i) x (e j))).det ∣ z

theorem Isolates.relation {x y : I} {z : ℤ} (h : Isolates x y z) (hx : x ∉ V) :
    Relation V (z • single y) := by
  obtain ⟨k,e,a,⟨b,rfl⟩,out,t,rfl⟩ := h
  rw [mul_comm,mul_smul]
  apply Relation.smul
  apply isolate_minor e (fun i => product (a i) x) (fun _ => missing_product hx _) _ b
  intro i j hv nz
  apply out i j _ (fun eq => hx (eq ▸ hv))
  rw [Perron.occurs]
  unfold product at nz
  unfold Perron.N
  exact_mod_cast nz

theorem isolates_single {x y a : I} {z : ℤ}
    (only : ∀ j, (B).Occurs a x j → j ≠ x → j = y)
    (div : product a x y ∣ z) : Isolates x y z := by
  refine ⟨1,fun _ => y,fun _ => a,⟨0,rfl⟩,fun _ j hj ne => ⟨0,(only j hj ne).symm⟩,?_⟩
  simpa [Matrix.det_fin_one] using div

theorem Test.local_output (t : Test V l) {x : I} (hx : x ∉ V)
    (b : SimpleClass (Center S.Category)) {m : ℕ} (factor : IndexFactor S m) :
    ∃ y ∈ V, y ≠ x ∧ localRow S b y ≠ 0 ∧
      ∀ z : ℤ, Isolates x y (z * ((m * localRow S b y : ℕ) : ℤ)) → (l : ℤ) ∣ z := by
  obtain ⟨y,hy,nz,keep⟩ := (t.localRows S b m factor).2
  refine ⟨y,hy,fun e => hx (e ▸ hy),nz,fun z h => keep z ?_⟩
  rw [← mul_smul]
  exact h.relation hx

def LocalMinor (x : I) (z : ℤ) : Prop :=
  ∃ (T : ClosedSimpleClasses ℂ C) (b : SimpleClass (Center T.Category)) (m : ℕ),
    IndexFactor T m ∧
    ∀ y, y ≠ x → localRow T b y ≠ 0 → Isolates x y (z * ((m * localRow T b y : ℕ) : ℤ))

theorem Test.dvd_local (t : Test V l) {x : I} (hx : x ∉ V) {z : ℤ}
    (h : LocalMinor x z) : (l : ℤ) ∣ z := by
  obtain ⟨T,b,m,factor,iso⟩ := h
  obtain ⟨y,_,ne,nz,keep⟩ := t.local_output T hx b factor
  exact keep z (iso y ne nz)

end PrimeOrbit

variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs

theorem of_local_minors (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (cover : ∀ l : ℕ, l.Prime → ∃ z, (PrimeOrbit.LocalMinor x z ∨ PrimeOrbit.Certificate x z) ∧
      ¬ (l : ℤ) ∣ z) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨l,t⟩ := PrimeOrbit.common_prime hw
  have out : x ∉ {i | w i ≠ 0} := fun nz => nz hx
  obtain ⟨z,h,miss⟩ := cover l t.prime
  exact miss (h.elim (t.dvd_local out) (t.dvd_certificate out))

/-- A central restriction supported on the target and labels which can
each be removed by a single product. The row need not be multiplicity-free. -/
theorem of_local_products (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (b : SimpleClass (Center S.Category)) {m : ℕ} (factor : IndexFactor S m)
    (elim : ∀ y, y ≠ x → localRow S b y ≠ 0 → ∃ a, (∀ j, (B).Occurs a x j → j ≠ x → j = y) ∧
      (fusionMultiplicity ℂ a.rep x.rep y.rep) ∣ m * localRow S b y) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_local_minors p hs s x
  intro l prime
  refine ⟨1,.inl ⟨S,b,m,factor,fun y ne nz => ?_⟩,(Nat.prime_iff_prime_int.mp prime).not_dvd_one⟩
  obtain ⟨a,out,div⟩ := elim y ne nz
  apply PrimeOrbit.isolates_single out
  rw [one_mul,PrimeOrbit.product]
  exact_mod_cast div

end CatLib.Frobenius.Tower
