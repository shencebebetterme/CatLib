/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:53:16 +08:00
-/
module

public import CatLib.ModularFunctor.LinkingSurgery
public import CatLib.GroupTheory.ZModCocycle
public import CatLib.Models.GradedVec.Twist.MetricLabels
public import CatLib.Modular.PositiveTwist

/-! # The cyclic modular category for linking Gauss sums

The associator of the graded model records the carry in addition of
residues. This realizes the quadratic twist at both even and odd levels.
For any ribbon fusion category with the same labelled tensor products,
dimensions and twists, the Hopf pairing is nondegenerate.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor.CyclicSurgery
open CategoryTheory MonoidalCategory Multiplicative AbelianThreeCocycle FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} [NeZero N] {q : ℂ}
  (hq : IsPrimitiveRoot q (if Odd N then N else 2 * N))

/-- The crossing phase as a unit. -/
def phase : ℂˣ := Units.mk0 q (hq.ne_zero (by split_ifs <;> simp [NeZero.ne N]))

theorem periods : phase hq ^ ((N : ℤ) * N) = 1 ∧ phase hq ^ ((2 : ℤ) * N) = 1 := by
  obtain ⟨h₂, hN⟩ := Matrix.quadraticGaussSum_periods (Matrix.quadraticGaussSum_admissible hq)
  constructor
  · apply Units.ext
    rw [← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hN
  · apply Units.ext
    rw [← Nat.cast_two (R := ℤ), ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    exact h₂

/-- The cocycle on `ℤ/N` including its carry associator. -/
def cocycle : cocycles (Multiplicative (ZMod N)) ℂˣ :=
  ofZMod N (phase hq) (periods hq).1 (periods hq).2

theorem metric : (Laws.preMetricForm (cocycle hq).property).IsMetric := by
  apply ofZMod_isMetric
  rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]
  change IsPrimitiveRoot (q ^ 2) N
  split_ifs at hq with h
  · exact hq.pow_of_coprime 2 (Nat.coprime_two_left.mpr h)
  · exact hq.pow (NeZero.pos _) rfl

/-- The category of cyclically graded vector spaces with the carry cocycle. -/
abbrev Model := RibbonModel (cocycle hq)

instance modular : ModularTensorCategory ℂ (Model hq) := RibbonModel.modular _ (metric hq)

/-- The simple classes are exactly the residues. -/
def labels : ZMod N ≃ SimpleClass (Model hq) := ofAdd.trans (RibbonModel.labels (cocycle hq))

/-- The tensor product of two labelled lines is the line of their sum. -/
def tensorLines (x y : ZMod N) :
    (labels hq x).rep ⊗ (labels hq y).rep ≅ (labels hq (x + y)).rep :=
  (SimpleClass.repOfIso (RibbonModel.line (cocycle hq) (ofAdd x)) ⊗ᵢ
    SimpleClass.repOfIso (RibbonModel.line (cocycle hq) (ofAdd y))) ≪≫
    RibbonModel.tensorLines _ _ _ ≪≫
    (SimpleClass.repOfIso (RibbonModel.line (cocycle hq) (ofAdd (x+y)))).symm

local notation "R" => RibbonModel.ribbon (cocycle hq)

theorem dimension (i : SimpleClass (Model hq)) : ribbonSimpleDimensionOver ℂ R i = 1 := by
  rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  exact RibbonModel.dimension _ _

theorem twist (x : ZMod N) : twistScalar ℂ R (labels hq x) = q ^ (x.val : ℤ) ^ 2 := by
  have e : (labels hq x).rep ≅ RibbonModel.line (cocycle hq) (ofAdd x) :=
    SimpleClass.repOfIso _
  rw [twistScalar_of_iso R _ e (RibbonModel.twist_line _ _)]
  change q ^ ((x.val : ℤ) * x.val) = _
  rw [sq]

section Realizations

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) (e : ZMod N ≃ SimpleClass C)
    (hmul : ∀ x y, Nonempty ((e x).rep ⊗ (e y).rep ≅ (e (x + y)).rep))
    (hd : ∀ x, ribbonSimpleDimensionOver ℂ r (e x) = 1)
    (ht : ∀ x, twistScalar ℂ r (e x) = q ^ (x.val : ℤ) ^ 2)

include ht in
private theorem twist_of_labels (x : Multiplicative (ZMod N)) :
    twistScalar ℂ r ((toAdd.trans e) x) =
      ((Laws.preMetricForm (cocycle hq).property).q x : ℂ) := by
  rw [Equiv.trans_apply, ht, sq]
  change _ = ((phase hq ^ ((x.toAdd.val : ℤ) * x.toAdd.val) : ℂˣ) : ℂ)
  rw [Units.val_zpow_eq_zpow_val]
  rfl

include hq hmul hd ht

/-- Modularity holds for every realization of the same simple fusion and twist data. -/
theorem modular_of_labels : r.IsModular ℂ :=
  modular_of_metric_labels r (toAdd.trans e) _ (fun x y => hmul x.toAdd y.toAdd)
    (fun x => hd x.toAdd) (twist_of_labels hq r e ht) (metric hq)

/-- The Hopf pairing of any such category is the cyclic Fourier pairing. -/
theorem sMatrix_of_labels (x y : ZMod N) :
    r.sMatrix ℂ (e x) (e y) = q ^ (2 * ((x.val : ℤ) * y.val)) := by
  have h := sMatrix_eq_of_pointed_labels r (toAdd.trans e) _
    (fun a b => hmul a.toAdd b.toAdd) (fun a => hd a.toAdd) (twist_of_labels hq r e ht)
  have he := congrFun (congrFun h (ofAdd x)) (ofAdd y)
  rw [Matrix.of_apply, PreMetricForm.pointedS, cocycle, ofZMod_polar,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, ← zpow_natCast,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at he
  exact he

/-- The categorical sum with a colour on every component agrees with the
quadratic Gauss sum, including when the matrix is singular. -/
theorem pointedColourSum_eq [Fintype (SimpleClass C)] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    pointedColourSum ℂ r A = Matrix.quadraticGaussSum N q A := by
  rw [pointedColourSum, quadraticGaussSum_eq_diagonal_upper (show q ≠ 0 from (phase hq).ne_zero) hA]
  symm
  refine Fintype.sum_equiv ((Equiv.refl ι).arrowCongr e) _ _ fun x => ?_
  simp only [GradedSurgery.colourWeight, GradedSurgery.rowWeight, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, ht, sMatrix_of_labels hq r e hmul hd ht]

end Realizations

local instance numbered : Fintype (SimpleClass (Model hq)) :=
  Fintype.ofEquiv _ (labels hq)

theorem globalDimension : ∑ i, ribbonSimpleDimensionOver ℂ R i ^ 2 = (N : ℂ) := by
  simp [dimension, ← Fintype.card_congr (labels hq), ZMod.card]

/-- The positive square root of the global dimension. -/
def dimRoot (N : ℕ) [NeZero N] : ℂˣ :=
  Units.mk0 (Real.sqrt N : ℂ) (by simp [NeZero.ne N])

/-- The explicit model realizes the nullity formula with no free anomaly parameter. -/
theorem linkingGaussSum_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    let B := A.map (Int.cast : ℤ → ℝ)
    let a := surgeryAnomaly ℂ R (RibbonModel.isModular _ (metric hq)) (dimRoot N)
    linkingGaussSum N q A = (Real.sqrt N : ℂ) ^ (Fintype.card ι - B.posInertia - B.negInertia) *
      ((Real.sqrt N : ℂ) * surgeryScalar (dimRoot N) a (Fintype.card ι) (-B.signature)
        (Matrix.quadraticGaussSum N q A)) := by
  refine linkingGaussSum_eq_cyclic_surgeryScalar ℂ R (labels hq).symm
    (fun i => by rw [dimension, one_pow]) ?_ hq (RibbonModel.isModular _ (metric hq)) (dimRoot N) ?_ A
  · intro i
    rw [← twist, Equiv.apply_symm_apply]
  · rw [globalDimension, dimRoot, Units.val_mk0, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

/-- Deloup's matrix formula with both the anomaly and the colour sum
computed in the graded ribbon model. -/
theorem linkingGaussSum_eq_pointedColourSum {ι : Type*} [Fintype ι] [LinearOrder ι]
    {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    let B := A.map (Int.cast : ℤ → ℝ)
    let a := surgeryAnomaly ℂ R (RibbonModel.isModular _ (metric hq)) (dimRoot N)
    linkingGaussSum N q A = (Real.sqrt N : ℂ) ^ (Fintype.card ι - B.posInertia - B.negInertia) *
      ((Real.sqrt N : ℂ) * surgeryScalar (dimRoot N) a (Fintype.card ι) (-B.signature)
        (pointedColourSum ℂ R A)) := by
  rw [pointedColourSum_eq hq R (labels hq) (fun x y => ⟨tensorLines hq x y⟩)
    (fun _ => dimension hq _) (twist hq) hA]
  exact linkingGaussSum_eq hq A

end CatLib.ModularFunctor.CyclicSurgery
