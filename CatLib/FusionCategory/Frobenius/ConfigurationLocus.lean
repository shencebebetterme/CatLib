/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:29:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrincipalPoints
public import CatLib.FusionCategory.Frobenius.DiagonalOpen

/-! # Configurations with nonzero sum as a principal open -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

def shape (n : ℕ) := {v : Fin n → ℂ | Injective v ∧ (∑ j, v j) ≠ 0}

abbrev Space (n : ℕ) := ↥(shape n)

variable (S : Type) [CommRing S] [Algebra S ℂ]

theorem locus_eq (n : ℕ) : Parameters.locus (product n S) = shape n := by
  ext v
  change aeval v _ ≠ 0 ↔ Injective v ∧ _
  rw [aeval_eq_eval₂Hom,product_eval,Finset.prod_ne_zero_iff]
  constructor
  · intro h
    refine ⟨fun i j e => ?_,h (some none) (Finset.mem_univ _)⟩
    by_contra n
    exact h (some (some ⟨(i,j),n⟩)) (Finset.mem_univ _) (sub_eq_zero.mpr e)
  rintro ⟨inj,ne⟩ (_|(_|a)) _
  · exact one_ne_zero
  · exact ne
  exact sub_ne_zero.mpr (inj.ne a.2)

variable {S}

theorem isOpen_shape (n : ℕ) : IsOpen (shape n) := by
  rw [← locus_eq ℂ]
  exact Parameters.isOpen _

instance (n : ℕ) : LocallyPathConnectedSpace (Space n) :=
  (isOpen_shape n).locallyPathConnectedSpace

def config {e : S →+* R} {v : Fin n → R} {D : Subring R}
    (h : Parameters e v D (product n S)) :
    let _ := h.scalars; Point S D ≃ₜ Space n :=
  let _ := h.scalars
  h.homeo.trans (Homeomorph.setCongr (locus_eq S n))

theorem value_config {e : S →+* R} {v : Fin n → R} {D : Subring R}
    (h : Parameters e v D (product n S)) :
    let _ := h.scalars; ∀ φ : Point S D, (config h φ).val = φ.hom ∘ h.var := by
  intro _ _
  rfl

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
