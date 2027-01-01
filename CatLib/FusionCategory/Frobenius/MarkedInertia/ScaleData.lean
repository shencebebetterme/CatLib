/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:11:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.ValuedTerms

/-! # Residues on two scales of a curve
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {k E : Type} [Field k] [Field E] {U : ValuationSubring E}
    {j : k →+* ResidueField U} {x y : E} {a b : k}

variable {n : ℕ} {z : Fin n → E} {Z : Set (Form n)} {c : Form n → k}

/-- Both colliding points and a common pole are allowed. -/
structure Scaled (j : k →+* ResidueField U) (z : Fin n → E)
    (Z : Set (Form n)) (c : Form n → k) : Prop where
  nonzero : ∀ d, c d ≠ 0
  scales : ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧ Reads j (a/b) 0 ∧
    ∀ d, Reads j (form z d / if d ∈ Z then a else b) (c d)

namespace Scaled

theorem forms (v : Scaled j z Z c) (d : Form n) : form z d ≠ 0 := by
  obtain ⟨a,b,_,_,_,r⟩ := v.scales
  intro h
  exact (r d).nonzero (v.nonzero d) (by rw [h,zero_div])

theorem ratio (v : Scaled j z Z c) (d t : Form n) (pr : t ∈ Z → d ∈ Z) :
    Reads j (form z d / form z t) (leadingRatio Z c d t) := by
  obtain ⟨a,b,na,nb,s,r⟩ := v.scales
  have h := (r d).div (r t) (v.nonzero t)
  by_cases e : t ∈ Z
  · rw [ite_eq_left e,ite_eq_left (pr e),div_div_div_cancel_right₀ na] at h
    simpa [leadingRatio,e] using h
  rw [ite_eq_right e] at h
  by_cases u : d ∈ Z
  · rw [ite_eq_left u] at h
    have g := h.mul s
    rw [show form z d / a / (form z t / b) * (a/b) = form z d / form z t by
      have nt := v.forms t
      field_simp,mul_zero] at g
    simpa [leadingRatio,u,e] using g
  rw [ite_eq_right u,div_div_div_cancel_right₀ nb] at h
  simpa [leadingRatio,u] using h

end Scaled

open CatLib.Frobenius.External.Companion.Affine.NormalExtension

variable {l : Type} [Field l] [Finite l] (t : AlgebraicClosure l →+* E) (U : ValuationSubring E)

def localConstants : AlgebraicClosure l →+* U :=
  t.codRestrict U.toSubring fun x => by
    change t x ∈ U
    rw [← U.valuation_le_one_iff]
    by_cases h : x = 0
    · simp [h]
    exact (Constants.value_of_constant t U x h).le

def residueConstants : AlgebraicClosure l →+* ResidueField U :=
  (residue U).comp (localConstants t U)

theorem reads_constant (b) : Reads (residueConstants t U) (t b) b :=
  ⟨localConstants t U b,rfl,rfl⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
