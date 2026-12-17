/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Codegrees.InducedUnit
public import CatLib.Classification.RankThree.Moments.CenterFirstMoment
public import CatLib.FusionCategory.Center.TraceDecomposition
public import CatLib.FusionCategory.Center.FormalCodegreeFusion
public import CatLib.FusionCategory.Center.FormalCodegreeTrace
public import CatLib.FusionRing.RankThree.CodegreeMass

/-! # Characters on the three summands of induction of the unit

Each loop acts by a scalar on a multiplicity-one summand of I(1). Composition
gives the fusion relations for these scalars. Evaluating the pivotal trace
in the same decomposition yields character orthogonality.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter CatLib.RankTwo
open scoped Matrix
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
private theorem transfer_trace_pair (p : PivotalStructure C) (h : p.IsSpherical) (P : Parameters)
    (l : Fin 3 ≃ SimpleClass C) (hl : l 0 = fusionUnitClass ℂ)
    (htab : categoryTable ℂ l = selfDualTable P.k P.l P.m P.n) (i j : Fin 3) :
    let Z := centralInductionObj ℂ (𝟙_ C)
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    FusionCenter.underlyingPivotalTrace ℂ p Z (transferEnd ℂ p (l j).rep ≫ transferEnd ℂ p (l i).rep) =
      if i = j then D else 0 := by
  intro Z D
  let tr := FusionCenter.underlyingPivotalTrace ℂ p Z
  have unit : tr (transferEnd ℂ p (l 0).rep) = D := by
    rw [hl, transferEnd_unit_rep]
    change quantumDimension ℂ ((𝟙 _) ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = _
    rw [Category.id_comp]
    change pivotalDimension ℂ p (⨁ fun i : SimpleClass C => (i.rep ⊗ 𝟙_ C) ⊗ i.repᘁ) = _
    rw [pivotalDimension_biproduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [pivotalDimension_tensor, pivotalDimension_tensor, pivotalDimension_unit, mul_one, pow_two]
    exact congrArg (_ * ·) (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (h i.rep).symm)
  have eq (a : Fin 3) : tr (transferEnd ℂ p (l a).rep) = if a = 0 then D else 0 := by
    split_ifs with ha
    · exact ha ▸ unit
    · exact transferEnd_trace_nonunit ℂ p _ (fun he => ha (l.injective (he.trans hl.symm)))
  rw [transferEnd_fusion, map_sum, ← Equiv.sum_comp l]
  change ∑ a : Fin 3, tr ((categoryTable ℂ l i j a) • transferEnd ℂ p (l a).rep) = _
  simp only [map_nsmul, eq, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, htab]
  fin_cases i <;> fin_cases j <;> simp [selfDualTable]

/-- The normalized squared dimensions of the constituents of I(1) are
the squared reciprocal formal codegrees of the self-dual rank-three ring. -/
theorem inducedUnit_codegree_mass (p : PivotalStructure C) (h : p.IsSpherical)
    (P : Parameters) (l : Fin 3 ≃ SimpleClass C) (hl : l 0 = fusionUnitClass ℂ)
    (htab : categoryTable ℂ l = selfDualTable P.k P.l P.m P.n)
    (D : ℂ) (hD : D = ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2)
    (hn : D ≠ 0) :
    ∑ b ∈ inducedUnitSupport (C := C), (pivotalDimension ℂ p b.rep.1 / D)^2 =
      1 - 2*(P.b : ℂ)/P.c := by
  classical
  have hr : Fintype.card (SimpleClass C) = 3 := by simpa using (Fintype.card_congr l).symm
  obtain ⟨b, ⟨e⟩⟩ := inducedUnit_decomposition hr
  let Z := centralInductionObj ℂ (𝟙_ C)
  let B (a : Fin 3) := (b a).1.rep
  let ι (a : Fin 3) : B a ⟶ Z := biproduct.ι B a ≫ e.inv
  let d (a : Fin 3) := pivotalDimension ℂ p (B a).1
  let T (i : Fin 3) := transferEnd ℂ p (l i).rep
  have nz (a) : ι a ≠ 0 := by
    intro hz
    have t : ι a ≫ (e.hom ≫ biproduct.π B a) = 𝟙 _ := by simp [ι]
    rw [hz, zero_comp] at t
    exact id_nonzero _ t.symm
  have span (a : Fin 3) : Module.finrank ℂ (B a ⟶ Z) = 1 := by
    simpa [B, Z, (b a).property] using (inducedUnit_multiplicities hr).2 (b a).1
  choose R hR using fun (a i : Fin 3) => (finrank_eq_one_iff_of_nonzero' (ι a) (nz a)).mp (span a) (ι a ≫ T i)
  let q (a : Fin 3) := d a / D
  have unit (a) : R a 0 = 1 := by
    apply smul_left_injective ℂ (nz a)
    change R a 0 • ι a = (1 : ℂ) • ι a
    have t0 : T 0 = 𝟙 _ := by dsimp only [T]; rw [hl, transferEnd_unit_rep]
    rw [hR, t0, Category.comp_id, one_smul]
  have weight (a i j) : ι a ≫ (T j ≫ T i) = (R a i * R a j) • ι a := by
    rw [← Category.assoc, ← hR, Linear.smul_comp, ← hR, smul_smul, mul_comm]
  have table (i j) : T j ≫ T i = ∑ k, (selfDualTable P.k P.l P.m P.n i j k) • T k := by
    have te := transferEnd_fusion ℂ p (l i) (l j)
    rw [← Equiv.sum_comp l] at te
    change _ = ∑ k : Fin 3, (categoryTable ℂ l i j k) • T k at te
    rwa [htab] at te
  have mul (a i j) : R a i * R a j = ∑ k, (selfDualTable P.k P.l P.m P.n i j k : ℂ) * R a k := by
    apply smul_left_injective ℂ (nz a)
    change (R a i * R a j) • ι a = _ • ι a
    rw [← weight, table, Preadditive.comp_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Nat.cast_smul_eq_nsmul ℂ, Linear.comp_smul, ← hR, smul_smul]
  have orth (i j) : ∑ a, q a * R a i * R a j = if i = j then 1 else 0 := by
    apply (mul_left_cancel₀ (a := D) hn)
    have tr := (diagonal_trace p e (T j ≫ T i) (fun a => R a i * R a j) (fun a => weight a i j)).symm.trans
      (transfer_trace_pair p h P l hl htab i j)
    rw [← hD] at tr
    rw [Finset.mul_sum]
    calc
      _ = ∑ a, (R a i * R a j) * d a := Finset.sum_congr rfl fun a _ => by dsimp only [q]; field_simp
      _ = _ := by simpa [mul_ite] using tr
  have mass := P.codegree_mass R q unit mul orth
  rw [Finset.sum_subtype (inducedUnitSupport (C := C)) (fun _ => Iff.rfl)]
  exact (Equiv.sum_comp b (fun a => (pivotalDimension ℂ p a.1.rep.1 / D)^2)).symm.trans mass

/-- The three summands of I(1) carry exactly the forced mass in
Proposition 5.1, for the actual squared ribbon dimensions of the center. -/
theorem inducedUnit_forced_mass (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (P : Parameters) (l : Fin 3 ≃ SimpleClass C) (hl : l 0 = fusionUnitClass ℂ)
    (htab : categoryTable ℂ l = selfDualTable P.k P.l P.m P.n) :
    let D := ∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re ^ 2
    let w := fun b : SimpleClass (Center C) => (ribbonTrace ℂ r b.rep (𝟙 b.rep)).re ^ 2 / D ^ 2
    ∑ b ∈ inducedUnitSupport (C := C), w b = 1 - 2*(P.b : ℝ)/P.c := by
  classical
  intro D w
  have dr (A : C) : ((pivotalDimension ℂ p A).re : ℂ) = pivotalDimension ℂ p A :=
    Complex.conj_eq_iff_re.mp (sphericalDimension_real p h A)
  have dc : (D : ℂ) = ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
    dsimp only [D]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, dr]
  have dp : 0 < D := (center_moment_zero_one p h r ht).1
  have hn : (D : ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have wc (b : SimpleClass (Center C)) :
      (w b : ℂ) = (pivotalDimension ℂ p b.rep.1 / (D : ℂ))^2 := by
    dsimp only [w]
    rw [centerDimension_eq_pivotalDimension p r ht, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_pow, dr, div_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [wc]
  convert inducedUnit_codegree_mass p h P l hl htab D dc hn using 1
  push_cast
  rfl

/-- After computing the mass at one and the first moment in the actual
center, the upper bound on the second moment implies Proposition 5.1. -/
theorem center_twoMomentBound_of_second (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (P : Parameters) (l : Fin 3 ≃ SimpleClass C) (hl : l 0 = fusionUnitClass ℂ)
    (htab : categoryTable ℂ l = selfDualTable P.k P.l P.m P.n) :
    let x := (pivotalDimension ℂ p (l 1).rep).re
    let y := (pivotalDimension ℂ p (l 2).rep).re
    let D := ∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re ^ 2
    let w := fun b : SimpleClass (Center C) => (ribbonTrace ℂ r b.rep (𝟙 b.rep)).re ^ 2 / D ^ 2
    let c := fun b : SimpleClass (Center C) => (twistScalar ℂ r b).re
    moment w c 2 ≤ (1+x+y)/D → P.TwoMomentBound x y := by
  intro x y D w c h₂
  have one : pivotalDimension ℂ p (l 0).rep = 1 := by
    rw [hl]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have total : D = 1 + x^2 + y^2 := by
    dsimp only [D]
    rw [← Equiv.sum_comp l, Fin.sum_univ_three, one]
    simp [x, y]
  obtain ⟨_, hw, h₀, h₁⟩ := center_moment_zero_one p h r ht
  apply twoMomentBound_of_moments P x y w c hw (inducedUnitSupport (C := C))
  · intro b hb
    dsimp only [c]
    rw [inducedUnitSupport_twist p r ht b hb, Complex.one_re]
  · exact (inducedUnit_forced_mass p h r ht P l hl htab).ge
  · exact h₀
  · rwa [← total]
  · rwa [← total]

end CatLib.RankThree
