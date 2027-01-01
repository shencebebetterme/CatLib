/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:39:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.SpecifiedDirection
public import CatLib.FusionCategory.Frobenius.WittScales

/-! # A common residue embedding for all lifted paths
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
open Shrinking IsLocalRing PathGeometry Travel
open scoped unitInterval
attribute [local instance] witt_zero

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    [PerfectRing k p] [Algebra (W p k) ℂ]

/-- The same valuation and residue embedding are used for every direction. -/
structure WittPlace (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (W p k) ℂ] where
  V : ValuationSubring ℂ
  bounded : ∀ a, algebraMap (W p k) ℂ a ∈ V
  zero : (p : ResidueField V) = 0
  j : k →+* ResidueField V
  reduces : ∀ a : W p k, residue V ⟨_,bounded a⟩ = j (constantCoeff a)

theorem witt_place (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    [Algebra (W p k) ℂ] : Nonempty (WittPlace p k) := by
  obtain ⟨V,sc,z⟩ := Shrinking.valuation p (WittVector.irreducible p (k := k)).not_isUnit
  have : CharP (ResidueField V) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr z
  obtain ⟨j,e⟩ := Mixed.wit_residue sc
  exact ⟨⟨V,sc,z,j,fun a => (DFunLike.congr_fun e a).symm⟩⟩

namespace WittPlace
variable (w : WittPlace p k)

omit [CharP k p] [PerfectRing k p] in
theorem scalar {α : Type} (u : Ultrafilter α) (b : W p k) :
    Residual u w.V (fun _ _ => algebraMap (W p k) ℂ b) (w.j (constantCoeff b)) :=
  ⟨_,w.reduces b,fun _ => tendsto_const_nhds⟩

omit [CharP k p] [PerfectRing k p] in
def lift (b : k) := algebraMap (W p k) ℂ (teichmuller p b)

omit [CharP k p] [PerfectRing k p] in
theorem residue_lift {α : Type} (u : Ultrafilter α) (b : k) :
    Residual u w.V (fun _ _ => lift (p := p) b) (w.j b) := by
  have h := w.scalar u (teichmuller p b)
  rw [show constantCoeff (teichmuller p b) = b from teichmuller_coeff_zero p b] at h
  exact h

end WittPlace

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
