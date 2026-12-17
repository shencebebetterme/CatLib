/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:11:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalGaussSums
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.Modular.CentralCharge
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.TensorCategory.Ribbon.RibbonPivotal
public import CatLib.TensorCategory.Semisimple.FusionConstructors

/-! # The central charge obstruction to pivotality

Lin, Wang and Zheng, *Pivotal and spherical structures on fusion categories*,
[Corollary 1.2](https://hexagonmath.org/pdf/2612.01691v2).
A pivot on a fusion category forces a pivot of charge one on every
braided model of its center. Transport of the mixed Gauss sum needs only
the balancing and intrinsic squared norms.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

section Charge
variable {C D : Type*} [Category* C] [Category* D]
  [FusionCategory ℂ C] [FusionCategory ℂ D] [BraidedCategory C] [BraidedCategory D]

/-- The mixed Gauss sum `∑ X, dᴸ(X) * dᴿ(X) * θ(X)` uses the intrinsic
squared norm as weight, even for a nonspherical pivot. -/
def pivotalGaussSum (p : PivotalStructure C) : ℂ :=
  letI := SimpleClass.fintype ℂ C
  ∑ i : SimpleClass C, squaredNormOfIso ℂ (p.iso.app i.rep) *
    balancedTwistScalar ℂ (pivotalBraidingTwist p) i

/-- Normalize the mixed Gauss sum by the positive square root of the
intrinsic dimension. The dimension is real and positive by
`categoricalDimOfIso_totallyPositive`. -/
def pivotalCentralCharge (p : PivotalStructure C) : ℂ :=
  pivotalGaussSum p /
    (Real.sqrt (categoricalDimOfIso ℂ (fun i : SimpleClass C => p.iso.app i.rep)).re : ℂ)

/-- The twist corresponding to the pivot of a balancing is the original twist. -/
theorem pivotalBraidingTwist_toPivotal {A : Type*} [Category* A] [MonoidalCategory A]
    [BraidedCategory A] [RigidCategory A] (t : BraidingTwist A) :
    pivotalBraidingTwist t.toPivotal = t := by
  have ext (s t : BraidingTwist A) (h : s.θ = t.θ) : s = t := by
    cases s
    cases t
    cases h
    rfl
  apply ext
  change (t.θ ≪≫ drinfeldNatIso A) ≪≫ (drinfeldNatIso A).symm = _
  simp

/-- A linear braided equivalence preserves the normalized mixed Gauss sum
after pulling the balancing back and composing it with the Drinfeld map. -/
theorem pivotalCentralCharge_pullback (E : LinearBraidedEquivalence ℂ C D)
    (p : PivotalStructure D) :
    pivotalCentralCharge ((pivotalBraidingTwist p).pullback E.equiv.functor).toPivotal =
      pivotalCentralCharge p := by
  let F := E.equiv.functor
  let t := pivotalBraidingTwist p
  let q := (t.pullback F).toPivotal
  unfold pivotalCentralCharge
  rw [categoricalDimOfIso_equivalence ℂ _ (fun i : SimpleClass D => p.iso.app i.rep) E.equiv]
  congr 1
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let e := SimpleClass.equivOfEquivalence E.equiv
  unfold pivotalGaussSum
  rw [pivotalBraidingTwist_toPivotal]
  apply Fintype.sum_equiv e
  intro i
  let := simple_obj F i.rep
  have norm : squaredNormOfIso ℂ (q.iso.app i.rep) =
      squaredNormOfIso ℂ (p.iso.app (e i).rep) := by
    let m : F.obj i.rep ≅ (doubleDual D).obj (F.obj i.rep) := p.iso.app (F.obj i.rep)
    exact (squaredNormOfIso_map ℂ (X := i.rep) F (q.iso.app i.rep) m).symm.trans
      (squaredNormOfIso_congr ℂ (A := (e i).rep) (SimpleClass.mapRepIso F i) _ m).symm
  apply congrArg₂ (· * ·) norm
  apply smul_left_injective ℂ (id_nonzero (F.obj i.rep))
  change balancedTwistScalar ℂ (t.pullback F) i • 𝟙 (F.obj i.rep) =
    balancedTwistScalar ℂ t (e i) • 𝟙 (F.obj i.rep)
  rw [← F.map_id, ← F.map_smul, balancedTwistScalar_smul_id, BraidingTwist.map_pullback, F.map_id]
  exact (Vafa.Balanced.twist_of_simple ℂ t (F.obj i.rep)).symm

/-- For a modular ribbon structure, normalization by the square root of
the intrinsic dimension agrees with normalization by the Gauss sum norm. -/
theorem pivotalCentralCharge_ribbon [Fintype (SimpleClass C)] (r : RibbonStructure C)
    (hm : r.IsModular ℂ) :
    pivotalCentralCharge r.toBraidingTwist.toPivotal = multiplicativeCentralCharge r := by
  let p := r.toBraidingTwist.toPivotal
  let s := fun i : SimpleClass C => p.iso.app i.rep
  have dim (i : SimpleClass C) : squaredNormOfIso ℂ (s i) = ribbonSimpleDimension r i ^ 2 := by
    have h : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (r.isSpherical i.rep).symm
    rw [show s i = p.iso.app i.rep from rfl, squaredNorm_pivotal, h, pow_two]
  have gauss : pivotalGaussSum p = ribbonGaussSum r := by
    unfold pivotalGaussSum ribbonGaussSum
    dsimp only [p]
    rw [pivotalBraidingTwist_toPivotal]
    apply Finset.sum_congr (by ext; simp)
    intro i _
    rw [balancedTwistScalar_ribbon, mul_comm]
    exact congrArg _ (dim i)
  have total : categoricalDimOfIso ℂ s = ((‖ribbonGaussSum r‖ : ℂ) ^ 2) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, gaussSum_mul_conj r hm]
    unfold categoricalDimOfIso
    exact Finset.sum_congr (by ext; simp) fun i _ => dim i
  rw [pivotalCentralCharge, gauss, total, ← Complex.ofReal_pow, Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg _)]
  rfl

end Charge

section Obstruction
variable {C D : Type*} [Category* C] [Category* D]
  [FusionCategory ℂ C] [FusionCategory ℂ D] [BraidedCategory D]

/-- The central pivot induced by an arbitrary pivot has charge one. -/
theorem pivotal_center_charge (p : PivotalStructure C) :
    letI := FusionCategory.center ℂ C
    pivotalCentralCharge (centerPivotal p) = 1 := by
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let s := fun i : SimpleClass C => p.iso.app i.rep
  let t := fun i : SimpleClass (Center C) => (centerPivotal p).iso.app i.rep
  have gauss : pivotalGaussSum (centerPivotal p) = categoricalDimOfIso ℂ s := by
    unfold pivotalGaussSum
    simp_rw [squaredNorm_pivotal]
    rw [categoricalDimOfIso_eq_pivotal_sum ℂ p]
    simpa only [zpow_one, PivotalSide.dim, centerBraidingTwist] using!
      pivotal_center_gaussSum p .left .right 1 (Or.inl rfl)
  obtain ⟨r, hr, h⟩ := (categoricalDimOfIso_totallyPositive ℂ s).choose_spec
    (algebraicClosure ℚ ℂ).val
  change categoricalDimOfIso ℂ s = (r : ℂ) at h
  rw [pivotalCentralCharge, gauss, pivotal_center_dimension_square ℂ p s t, h,
    ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hr.le]
  exact div_self (Complex.ofReal_ne_zero.mpr hr.ne')

/-- The same normalization for the half-braiding convention of Lin–Wang–Zheng,
where `c(X,Y)` is the inverse of CatLib's crossing of `Y` with `X`. -/
theorem pivotal_center_charge_reverse (p : PivotalStructure C) :
    letI := FusionCategory.center ℂ C
    letI := reverseBraiding (Center C)
    pivotalCentralCharge (centerPivotal p) = 1 := by
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  have sums := (pivotal_center_gaussSum_reverse p .left .right 1 (Or.inl rfl)).trans
    (pivotal_center_gaussSum p .left .right 1 (Or.inl rfl)).symm
  refine Eq.trans ?_ (pivotal_center_charge p)
  unfold pivotalCentralCharge
  apply congrArg (· / _)
  unfold pivotalGaussSum
  simp_rw [squaredNorm_pivotal]
  simpa only [zpow_one, PivotalSide.dim, centerBraidingTwist, reversePivotalTwistScalar] using! sums

/-- Lin–Wang–Zheng, Corollary 1.2. If every pivot on a braided model of
`Center C` has charge different from one, `C` admits no pivot. -/
theorem no_pivot_of_center_charge (E : LinearBraidedEquivalence ℂ (Center C) D)
    (h : ∀ j : PivotalStructure D, pivotalCentralCharge j ≠ 1) :
    IsEmpty (PivotalStructure C) := by
  let := FusionCategory.center ℂ C
  constructor
  intro p
  exact h _ ((pivotalCentralCharge_pullback E.symm (centerPivotal p)).trans
    (pivotal_center_charge p))

/-- Corollary 1.2 for the authors' reversed half-braiding convention. -/
theorem no_pivot_of_reverse_center_charge
    (E : letI := reverseBraiding (Center C)
         LinearBraidedEquivalence ℂ (Center C) D)
    (h : ∀ j : PivotalStructure D, pivotalCentralCharge j ≠ 1) :
    IsEmpty (PivotalStructure C) := by
  let := FusionCategory.center ℂ C
  let := reverseBraiding (Center C)
  constructor
  intro p
  exact h _ ((pivotalCentralCharge_pullback E.symm (centerPivotal p)).trans
    (pivotal_center_charge_reverse p))

/-- In particular, a unique pivot of charge `-1` on a braided model of
`Center C` obstructs all pivotal structures on `C`. -/
theorem no_pivot_of_unique_center_charge (E : LinearBraidedEquivalence ℂ (Center C) D)
    [Subsingleton (PivotalStructure D)] (j : PivotalStructure D)
    (hj : pivotalCentralCharge j = -1) : IsEmpty (PivotalStructure C) := by
  apply no_pivot_of_center_charge E
  intro q
  rw [Subsingleton.elim q j, hj]
  norm_num

/-- For a modular ribbon model with a unique pivot, it suffices to compute
the usual multiplicative central charge. -/
theorem no_pivot_of_unique_center_ribbon (E : LinearBraidedEquivalence ℂ (Center C) D)
    [Fintype (SimpleClass D)] [Subsingleton (PivotalStructure D)]
    (r : RibbonStructure D) (hm : r.IsModular ℂ) (hr : multiplicativeCentralCharge r ≠ 1) :
    IsEmpty (PivotalStructure C) := by
  apply no_pivot_of_center_charge E
  intro j
  rw [Subsingleton.elim j r.toBraidingTwist.toPivotal, pivotalCentralCharge_ribbon r hm]
  exact hr

end Obstruction
end CatLib.FusionCenter
