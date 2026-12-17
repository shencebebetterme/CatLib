/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:16:52 +08:00
-/
import CatLib.TwoCategory.Center.Realization

/-! The cocycle `c((a,b),(c,d)) = a*d` on two integral coordinates.
The general center sees the difference from the trivial cocycle in
the comparison for a product, even with identical ambient label. -/

noncomputable section
namespace TwoRealizationTests
open CategoryTheory CatLib.TwoCategory CatLib.TwoCategory.HigherCenter

abbrev L := Multiplicative ℤ × Multiplicative ℤ

def area : Z₁ L ℤ where
  label := ⟨1, fun x => (one_mul _).trans (mul_one _).symm⟩
  cell _ _ _ a b := a.1.toAdd * b.2.toAdd
  left _ _ _ := zero_mul _
  right _ _ _ := mul_zero _
  pentagon _ _ _ _ a b c := by
    change a.1.toAdd * b.2.toAdd + (a.1.toAdd + b.1.toAdd) * c.2.toAdd =
      b.1.toAdd * c.2.toAdd + a.1.toAdd * (b.2.toAdd + c.2.toAdd)
    rw [mul_add, add_mul]
    abel

def e := (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ))
def d := ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ))

example : (realizeCenter area).val.half.UnitNormalized := (realizeCenter area).property

theorem comparison :
    ((realizeCenter area).val.half.expand (trivial e) (trivial d)).hom.app () = 1 ∧
    ((realizeCenter area).val.half.expand (trivial d) (trivial e)).hom.app () = 0 :=
  ⟨rfl,rfl⟩

def flat : Z₁ L ℤ := trivial area.label

theorem no_central_arrow :
    IsEmpty ((realizeCenter area).val.Hom (realizeCenter flat).val) := by
  constructor
  intro F
  let f := extractGauge F
  have p := f.square () () () e d
  have q := f.square () () () d e
  change 1 + f.cmp () () (e * d) = f.cmp () () e + f.cmp () () d + 0 at p
  change 0 + f.cmp () () (d * e) = f.cmp () () d + f.cmp () () e + 0 at q
  rw [mul_comm d e, add_comm (f.cmp () () d)] at q
  exact one_ne_zero (add_right_cancel (p.trans q.symm))

example {G K : Type*} [Group G] [AddCommGroup K] (C D : Normalized G K) :
    (extractCenter C ⟶ extractCenter D) ≌ C.val.Hom D.val :=
  Normalized.homEquivalence C D

#print axioms Point.compatible_iff
#print axioms Comparisons.graySplitLast
#print axioms Comparisons.graySplitFirst
#print axioms realizeCenter
#print axioms extractCenter
#print axioms extract_realize
#print axioms realize_extract
#print axioms realize_extract_crossing
#print axioms realize_extract_expand
#print axioms centerClassification
#print axioms extract_realizeGauge
#print axioms realize_extractGauge
#print axioms realizeHomFullyFaithful
#print axioms localEquivalence
#print axioms Normalized.homEquivalence
#print axioms comparison
#print axioms no_central_arrow

end TwoRealizationTests
