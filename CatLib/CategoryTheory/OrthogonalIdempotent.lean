/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:45:47 +08:00
-/
module

public import CatLib.CategoryTheory.CStarEnd
public import CatLib.CategoryTheory.DaggerKaroubi
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-! # Orthogonal images of idempotents

If `e² = e` in a C*-algebra, the element `b = e + e† - 1` is invertible
and `p = e b⁻¹` is the orthogonal projection with the same image as `e`.
Consequently the dagger Karoubi envelope of a C*-category contains, up to
isomorphism, all of its algebraic idempotent summands.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Idempotents

/-- Every idempotent in a unital C*-algebra has a projection with the same
range, characterized here by `ep = p` and `pe = e`. -/
theorem exists_projection_of_idempotent {A : Type*} [CStarAlgebra A] {e : A} (he : e * e = e) :
    ∃ p : A, IsStarProjection p ∧ e * p = p ∧ p * e = e := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let b := e + star e - 1
  have hs : star e * star e = star e := by simpa only [star_mul] using congrArg star he
  have hb : star b = b := by simp [b, add_comm]
  have square : b * b = 1 + star (e - star e) * (e - star e) := by
    dsimp [b]
    rw [star_sub, star_star]
    noncomm_ring [he, hs]
  have ub : IsUnit b := isUnit_mul_self_iff.mp (square ▸
    (isStrictlyPositive_one.add_nonneg (star_mul_self_nonneg (e - star e))).isUnit)
  let v : A := ↑ub.unit⁻¹
  have bv : b * v = 1 := ub.mul_val_inv
  have vb : v * b = 1 := ub.val_inv_mul
  have be : b * e = star e * e := by dsimp [b]; noncomm_ring [he]
  have eb : star e * b = star e * e := by dsimp [b]; noncomm_ring [hs]
  let p := e * v
  have pb : p * b = e := by simp only [p, mul_assoc, vb, mul_one]
  have bp : b * p = star e := by rw [show b * p = (b * e) * v from (mul_assoc ..).symm,
    be, ← eb, mul_assoc, bv, mul_one]
  have pe : p * e = e := ub.isRegular.1 (by change b * (p * e) = b * e; rw [← mul_assoc, bp, be])
  refine ⟨p, ⟨?_, ?_⟩, ?_, pe⟩
  · change p * (e * v) = p
    rw [← mul_assoc, pe]
  · change star p = p
    apply ub.isRegular.2
    change star p * b = p * b
    simpa only [star_mul, hb, star_star, pb] using (congrArg star bp)
  · change e * (e * v) = e * v
    rw [← mul_assoc, he]

namespace DaggerKaroubi
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]

/-- The inclusion of orthogonal summands into the ordinary Karoubi envelope
is an equivalence. The inverse replaces each idempotent by its range projection. -/
instance inclusionIsEquivalence : (selfAdjointIdempotents C).ι.IsEquivalence where
  essSurj := ⟨fun E => by
    let := CStarCategory.endAlgebra E.X
    obtain ⟨p, ⟨idem, sa⟩, ep, pe⟩ := exists_projection_of_idempotent
      (e := End.of E.p) (End.ext E.idem)
    let P : DaggerKaroubi C := ⟨⟨E.X, p.asHom, congrArg End.asHom idem⟩, congrArg End.asHom sa⟩
    have left : p.asHom ≫ E.p = p.asHom := congrArg End.asHom ep
    have right : E.p ≫ p.asHom = E.p := congrArg End.asHom pe
    have pp : p.asHom ≫ p.asHom = p.asHom := congrArg End.asHom idem
    refine ⟨P, ⟨{
      hom := ⟨p.asHom, by change p.asHom ≫ p.asHom ≫ E.p = _; rw [left, pp]⟩
      inv := ⟨E.p, by change E.p ≫ E.p ≫ p.asHom = _; rw [right, E.idem]⟩
      hom_inv_id := Karoubi.Hom.ext left
      inv_hom_id := Karoubi.Hom.ext right }⟩⟩⟩

end DaggerKaroubi
end CatLib
