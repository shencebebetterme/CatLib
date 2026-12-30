/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:04:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineFrobenius
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Reduction of a specialization

An integral lift of the generic point of a curve also determines a
lift of every point at which all the coordinates are regular. At a
point of the open, inertia acts trivially, and the ordinary residue
formula computes Frobenius upstairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension.Specialization

variable {R A F K L : Type} [CommRing R] [Group A]
  {P : NormalExtension R} {D : R} {π : P.G →* A}
  [TopologicalSpace A] [Field K] [Field L] [Algebra K L]
  {x : R →+* K} (T : Specialization π x L)
  (w : ValuationSubring L) (ok : ∀ r, algebraMap K L (x r) ∈ w)

include ok in
theorem integral_at (s : P.S) : T.point s ∈ w := by
  let i := ((algebraMap K L).comp x).codRestrict w ok
  have e : (algebraMap w L).comp i = T.point.comp (algebraMap R P.S) :=
    RingHom.ext fun r => (T.above r).symm
  have hr := IsIntegral.map_of_comp_eq i T.point e (Algebra.IsIntegral.isIntegral (R := R) s)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  rw [← hz]
  exact z.property

def reduce : P.S →+* IsLocalRing.ResidueField w :=
  (IsLocalRing.residue w).comp (T.point.codRestrict w (T.integral_at w ok))

theorem reduce_eq_zero (s : P.S) : T.reduce w ok s = 0 ↔ w.valuation (T.point s) < 1 := by
  rw [reduce,RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,w.valuation_lt_one_iff]
  rfl

theorem inertia (h : P.Unramified D π) (nz : T.reduce w ok (algebraMap R _ D) ≠ 0)
    (g : Gal(L/K)) (hg : ∀ a ∈ w, w.valuation (g a - a) < 1) :
    T.map g = 1 := by
  obtain ⟨b,e,hb⟩ := T.lift g
  rw [← e]
  refine h _ ⟨_,inferInstance,T.reduce w ok,nz,fun s => sub_eq_zero.mp ?_⟩
  rw [← map_sub,reduce_eq_zero,map_sub,hb]
  exact hg _ (T.integral_at w ok s)

theorem frob_reduce {g : Gal(L/K)} {b : P.G}
    (hb : ∀ s, T.point (b • s) = g (T.point s))
    {n : ℕ} (fr : ∀ a ∈ w, w.valuation (g a - a^n) < 1) (s : P.S) :
    T.reduce w ok (b • s) = T.reduce w ok s ^ n := by
  apply sub_eq_zero.mp
  rw [← map_pow,← map_sub,reduce_eq_zero,map_sub,map_pow,hb]
  exact fr _ (T.integral_at w ok s)

end NormalExtension.Specialization
end CatLib.Frobenius.External.Companion.Affine
