/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:48:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SampleParameters
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Polynomial interpolation between two points in an affine open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Polynomial
variable {J k R S : Type} [CommRing k] [CommRing R] [CommRing S]

def segment (c : k →+* R) (a b : J → R) : MvPolynomial J k →+* R[X] :=
  MvPolynomial.eval₂Hom (C.comp c) fun j => C (a j) + X * (C (b j) - C (a j))

theorem segment_zero (c : k →+* R) (a b : J → R) :
    (evalRingHom 0).comp (segment c a b) = MvPolynomial.eval₂Hom c a := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [segment]
  · intro i
    simp [segment]

theorem segment_one (c : k →+* R) (a b : J → R) :
    (evalRingHom 1).comp (segment c a b) = MvPolynomial.eval₂Hom c b := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [segment]
  · intro i
    simp [segment]

theorem segment_map (c : k →+* R) (a b : J → R) (i : R →+* S) :
    (mapRingHom i).comp (segment c a b) = segment (i.comp c) (i ∘ a) (i ∘ b) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [segment]
  · intro j
    simp [segment]

theorem map_eval (c : k →+* R) (a : J → R) (i : R →+* S) :
    i.comp (MvPolynomial.eval₂Hom c a) = MvPolynomial.eval₂Hom (i.comp c) (i ∘ a) := by
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp

open Polynomial Filter
variable {T K : Type} [Field K] {u : Ultrafilter T}
local notation "Ω" => Germ (u : Filter T) K
local notation "π₀" => Germ.coeRingHom (R := K) (u : Filter T)
variable [IsAlgClosed K] [Infinite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {φ : T → K →+* K} {x y : T → J → K}

/-- The marked coefficients and the auxiliary samples can all be
chosen over the fixed fields of the corresponding endomorphisms. -/
theorem ready_segment (A : Subfield (Germ (u : Filter T) K)) (cl : IsAlgClosed A)
    (constants : ∀ z : K, constGerm u z ∈ A) (fix : ∀ z ∈ A, lift φ z = z)
    (c : k →+* K) (D : MvPolynomial J k)
    (mx : ∀ j, π₀ (fun t => x t j) ∈ A) (my : ∀ j, π₀ (fun t => y t j) ∈ A)
    (nx : ∀ᶠ t in (u : Filter T), MvPolynomial.eval₂Hom c (x t) D ≠ 0)
    (ny : ∀ᶠ t in (u : Filter T), MvPolynomial.eval₂Hom c (y t) D ≠ 0)
    (n : ℕ) (need : Type → ℕ) :
    ∀ᶠ t in (u : Filter T), Ready p n need (φ t) (segment c (x t) (y t) D) := by
  let a : J → coefficients A := fun j => ⟨_,mx j⟩
  let b : J → coefficients A := fun j => ⟨_,my j⟩
  let r : k →+* coefficients A :=
    ((Pi.constRingHom T K).comp c).codRestrict (coefficients A) (fun z => constants _)
  let f := segment r a b D
  have eq (t) : f.map (specialize A t) = segment c (x t) (y t) D :=
    RingHom.congr_fun (segment_map r a b (specialize A t)) D
  have h := ready (p := p) f cl constants fix (nx.mono fun t u => by
    rw [eq]
    exact mt (fun e => (RingHom.congr_fun (segment_zero c (x t) (y t)) D).symm.trans e) u)
    (ny.mono fun t u => by
      rw [eq]
      exact mt (fun e => (RingHom.congr_fun (segment_one c (x t) (y t)) D).symm.trans e) u) n need
  exact h.mono fun t m => eq t ▸ m

end CatLib.Frobenius.External.Companion.Evaluation
