/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Completion along a descending family of ideals

The ring is the inverse limit of the quotients by a decreasing sequence
of ideals. Projection, evaluation and summation need only compatibility
of the residues. The ideals need not be powers of a single ideal.
-/

@[expose] public section
noncomputable section
namespace CatLib

variable {R S : Type*} [CommRing R] [CommRing S] {I : ℕ → Ideal R}

/-- Compatible residues for an arbitrary descending ideal filtration. -/
def compatibleResidues (I : ℕ → Ideal R) (h : Antitone I) :
    Subring (∀ n, R ⧸ I n) where
  carrier := {x | ∀ ⦃m n⦄ (e : m ≤ n), Ideal.Quotient.factor (h e) (x n) = x m}
  mul_mem' hx hy m n e := by simp [hx e, hy e]
  one_mem' m n e := by simp
  add_mem' hx hy m n e := by simp [hx e, hy e]
  zero_mem' m n e := by simp
  neg_mem' hx m n e := by simp [hx e]

abbrev IdealCompletion (I : ℕ → Ideal R) (h : Antitone I) := ↥(compatibleResidues I h)

namespace IdealCompletion

variable {h : Antitone I}

def proj (n : ℕ) : IdealCompletion I h →+* R ⧸ I n :=
  (Pi.evalRingHom _ n).comp (compatibleResidues I h).subtype

theorem factor_proj (x : IdealCompletion I h) {m n : ℕ} (e : m ≤ n) :
    Ideal.Quotient.factor (h e) (proj n x) = proj m x :=
  x.property e

@[ext] theorem ext {x y : IdealCompletion I h} (e : ∀ n, proj n x = proj n y) : x = y :=
  Subtype.ext (funext e)

def ofRing : R →+* IdealCompletion I h :=
  (RingHom.pi fun i => Ideal.Quotient.mk (I i)).codRestrict (compatibleResidues I h)
    fun _ _ _ _ => rfl

@[simp] theorem proj_ofRing (n : ℕ) (x : R) :
    proj n (ofRing (h := h) x) = Ideal.Quotient.mk (I n) x := rfl

theorem proj_surjective (n : ℕ) : Function.Surjective (proj (h := h) n) := by
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨ofRing x,rfl⟩

theorem proj_eq_mk_of_le {x : IdealCompletion I h} {m n : ℕ} (e : m ≤ n) {p : R}
    (hp : proj n x = Ideal.Quotient.mk _ p) : proj m x = Ideal.Quotient.mk _ p := by
  rw [← factor_proj x e, hp, Ideal.Quotient.factor_mk]

theorem exists_proj_eq_mk (x : IdealCompletion I h) (n : ℕ) :
    ∃ p : R, proj n x = Ideal.Quotient.mk _ p :=
  (Ideal.Quotient.mk_surjective _).imp fun _ e => e.symm

/-- Realize a sequence respecting the filtration as a single element. -/
def ofCompatible (p : ℕ → R) (hp : ∀ m n, m ≤ n → p n - p m ∈ I m) :
    IdealCompletion I h :=
  ⟨fun n => Ideal.Quotient.mk _ (p n), fun m n e => Ideal.Quotient.eq.mpr (hp m n e)⟩

@[simp] theorem proj_ofCompatible (p : ℕ → R) (hp : ∀ m n, m ≤ n → p n - p m ∈ I m)
    (n : ℕ) : proj n (ofCompatible (h := h) p hp) = Ideal.Quotient.mk _ (p n) := rfl

theorem exists_coherent (x : IdealCompletion I h) :
    ∃ p : ℕ → R, (∀ n, proj n x = Ideal.Quotient.mk _ (p n)) ∧
    ∀ m n, m ≤ n → p n - p m ∈ I m := by
  choose p hp using exists_proj_eq_mk x
  exact ⟨p, hp, fun m n e =>
    Ideal.Quotient.eq.mp ((proj_eq_mk_of_le e (hp n)).symm.trans (hp m))⟩

/-- Lift any ring homomorphism vanishing on one step of the filtration. -/
def lift (f : R →+* S) {n : ℕ} (hf : ∀ x ∈ I n, f x = 0) :
    IdealCompletion I h →+* S :=
  (Ideal.Quotient.lift (I n) f hf).comp (proj n)

theorem lift_eq (f : R →+* S) {n : ℕ} (hf : ∀ x ∈ I n, f x = 0)
    {x : IdealCompletion I h} {m : ℕ} (e : n ≤ m) {p : R}
    (hp : proj m x = Ideal.Quotient.mk _ p) : lift f hf x = f p := by
  rw [lift, RingHom.comp_apply, proj_eq_mk_of_le e hp, Ideal.Quotient.lift_mk]

/-- Sum terms whose ith residue vanishes at stage i. -/
def series (x : ℕ → IdealCompletion I h) (hx : ∀ i, proj i (x i) = 0) :
    IdealCompletion I h :=
  ⟨fun n => ∑ i ∈ Finset.range n, proj n (x i), fun m n e => by
    simp only [map_sum, factor_proj _ e]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr e) fun i _ hi => ?_).symm
    rw [← factor_proj (x i) (not_lt.mp (Finset.mem_range.not.mp hi)), hx, map_zero]⟩

theorem proj_series (x : ℕ → IdealCompletion I h) (hx : ∀ i, proj i (x i) = 0) (n : ℕ) :
    proj n (series x hx) = ∑ i ∈ Finset.range n, proj n (x i) := rfl

section Map
variable {J : ℕ → Ideal S} {h' : Antitone J} (f : R →+* S)
    (hf : ∀ n, I n ≤ Ideal.comap f (J n))

/-- A filtration-preserving map acts on the completions. -/
def map : IdealCompletion I h →+* IdealCompletion J h' :=
  (RingHom.pi fun n => (Ideal.quotientMap _ f (hf n)).comp (proj n)).codRestrict
    (compatibleResidues J h') fun x m n e => by
      obtain ⟨p, hp⟩ := exists_proj_eq_mk x n
      simp only [RingHom.pi_apply, RingHom.comp_apply, proj_eq_mk_of_le e hp, hp,
        Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]

theorem proj_map {n : ℕ} {x : IdealCompletion I h} {p : R}
    (hp : proj n x = Ideal.Quotient.mk _ p) :
    proj n (map (h' := h') f hf x) = Ideal.Quotient.mk _ (f p) := by
  change Ideal.quotientMap _ f (hf n) (proj n x) = _
  rw [hp]
  exact Ideal.quotientMap_mk

@[simp] theorem map_ofRing (x : R) :
    map (h := h) (h' := h') f hf (ofRing x) = ofRing (f x) :=
  ext fun n => proj_map f hf (proj_ofRing n x)

end Map

end IdealCompletion

end CatLib
