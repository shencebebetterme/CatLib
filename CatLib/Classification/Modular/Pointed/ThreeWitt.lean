/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:24:52 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.FusionCategory.Witt.Galois
public import CatLib.FusionCategory.Witt.PointedLabels

/-! # The two oriented Witt classes of a metric group of order three

Use the self-braiding of a generator as the coordinate. The two possible
generators have the same self-braiding. Changing that coordinate to its
inverse negates the Witt class.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Three
open CategoryTheory MonoidalCategory PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev label (i : Fin 2) : Label := ⟨.cyclicThree,i⟩
abbrev value (i : Fin 2) : WittGroup ℂ := Witt.classOf (label i).wittModel

def coordinate (i : Fin 2) : ℂ := ((label i).form.q (Cyclic.gen 3) : ℂ)

theorem coordinate_eq (i : Fin 2) :
    coordinate i = Complex.exp (2 * Real.pi * Complex.I * (2 * i.val + 2) / 6) := by
  fin_cases i
  · exact (root_natCast 6 2).trans (by norm_num)
  · exact (root_natCast 6 4).trans (by norm_num)

theorem form_eq (i : Fin 2) (g : Cyclic 3) :
    ((label i).form.q g : ℂ) = coordinate i ^ (g.toAdd.val * g.toAdd.val) := by
  let z : ZMod 6 := 2 * (i.val : ZMod 6) + 2
  change (root ((g.toAdd.val * g.toAdd.val) • z) : ℂ) = _
  rw [root_nsmul, Units.val_pow_eq_pow_val]
  fin_cases i <;> rfl

theorem value_injective : Function.Injective value := by
  intro i j e
  have h : label i = label j :=
    (Label.prime_eq_iff (a := label i) (b := label j) Nat.prime_three Nat.prime_three).mp (Subtype.ext e)
  exact (Sigma.mk.inj h).2.eq

theorem value_neg (i : Fin 2) : value (1-i) = -value i := by
  have h : value 1 = -value 0 := by
    change (label 1).witt.val = -(label 0).witt.val
    exact Label.cyclicThree_one.trans (congrArg (fun x => -x.val) Label.cyclicThree_zero.symm)
  fin_cases i
  · exact h
  · exact (neg_neg (value 0)).symm.trans (congrArg Neg.neg h.symm)

theorem value_ne_neg (i : Fin 2) : value i ≠ -value i := by
  rw [← value_neg]
  exact fun e => (show ∀ j : Fin 2, j ≠ 1-j by decide) i (value_injective e)

/-- The Galois action on the Witt group uses the same orientation as the
action on the scalar in the simple self-crossing. -/
theorem conjugate_value (σ : ℂ ≃+* ℂ) (i j : Fin 2)
    (h : σ (coordinate i) = coordinate j) :
    Witt.conjugate σ (value i) = value j := by
  have q (g : Cyclic 3) : σ ((label i).form.q g : ℂ) = ((label j).form.q g : ℂ) := by
    rw [form_eq,form_eq,map_pow,h]
  have self (g : Cyclic 3) :
      letI := FusionCategory.conjugate (C := (label i).Model) σ
      (β_ ((label i).line g) ((label i).line g)).hom =
        ((label j).form.q g : ℂ) • 𝟙 _ := by
    have eq := conjugate_smul σ ((label i).form.q g : ℂ)
      (𝟙 ((label i).line g ⊗ (label i).line g))
    rw [q g] at eq
    exact ((label i).self g).trans eq.symm
  rw [value,Witt.conjugate_classOf]
  let := FusionCategory.conjugate (C := (label i).Model) σ
  have E := (braided_equivalent_iff_simple_isometry ℂ (label i).groupOfSimples
    (label j).groupOfSimples (q := (label j).form.q) (q' := (label j).form.q)
    self (label j).self).mpr ⟨MulEquiv.refl _,fun _ => rfl⟩
  exact Witt.of_equivalence (X := (label i).wittModel.conjugate σ)
    (Y := (label j).wittModel) E.some

end CatLib.LowRankPointed.Three
