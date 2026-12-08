module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.TwistMeasure
public import CatLib.Classification.RankThree.Cubic.CyclotomicMeasure
public import CatLib.Classification.RankThree.Moments.CenterFirstMoment
public import CatLib.Classification.RankThree.SphericalCover.SignedField

/-! # The normalized induction traces in the signed cubic calculation -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.RankTwo CatLib.SelfDualSphericalization
open scoped Matrix
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

section Spherical

variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
  [IsFusionCategory ℂ (Center E)] [Fintype (SimpleClass (Center E))]
  (p : PivotalStructure E) (h : p.IsSpherical)

/-- Normalize the trace of the even twist power on induction by the
spherical global dimension of the base. -/
def normalizedInductionTrace (n : ℕ) (i : SimpleClass E) : ℂ :=
  inductionTwistTrace (FusionCenter.ribbonCenterOfSpherical ℂ p h) i (2*n) /
    ∑ j : SimpleClass E, pivotalDimension ℂ p j.rep ^ 2

omit [Fintype (SimpleClass (Center E))] in
theorem normalizedInductionTrace_unit (n : ℕ) :
    normalizedInductionTrace p h n (fusionUnitClass (C := E) ℂ) = 1 := by
  rw [normalizedInductionTrace, inductionTwistTrace_unit p h _ (centerBraidingTwist_induced p),
    div_self (sphericalGlobalDimension_ne_zero p h)]

/-- All even center moments equal the dimension-weighted sums of the
normalized even induction traces. -/
theorem centerWeight_twistPower (n : ℕ) :
    let D := ∑ i : SimpleClass E, pivotalDimension ℂ p i.rep ^ 2
    ∑ b, centerWeight p b * centerTwistSquare p h b ^ n =
      ∑ i, (pivotalDimension ℂ p i.rep / D) * normalizedInductionTrace p h n i := by
  intro D
  let r := FusionCenter.ribbonCenterOfSpherical ℂ p h
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have gs := center_gaussSum_pow p r ht (2*n)
  simp_rw [centerDimension_eq_pivotalDimension p r ht] at gs
  change (∑ b : SimpleClass (Center E), (pivotalDimension ℂ p b.rep.1 / D)^2 *
      (twistScalar ℂ r b ^ 2)^n) =
    ∑ i : SimpleClass E, (pivotalDimension ℂ p i.rep / D) * (inductionTwistTrace r i (2*n) / D)
  conv_lhs => simp only [div_pow, ← pow_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  conv_rhs => simp only [div_mul_div_comm, ← pow_two, ← Finset.sum_div]
  rw [gs]

end Spherical

section Signed
open scoped CatLib.SelfDualSphericalization.Cover
open CatLib.SphericalCover (signScalar uniform signedRepIso uniform_component)
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C)

omit [Fintype (SimpleClass C)] in
theorem signedSimple_positive_unit (hu : e 0 = fusionUnitClass ℂ) :
    simpleClasses sd (false,e 0) = fusionUnitClass ℂ := by
  rw [hu]
  let u := fusionUnitClass (C := C) ℂ
  let t := comparison sd
  let z : uniform t false u.rep ≅ positive sd u := SphericalCover.isoMk (Iso.refl _) (by
    simp only [Iso.refl_hom, Category.id_comp, uniform_component]
    simp [positive, lift, signScalar, t])
  let v := signedRepIso t false u ≪≫ z ≪≫ positiveUnitIso sd ≪≫ (fusionUnitClassRepIso (C := Cover sd) ℂ).symm
  exact (SimpleClass.of_rep _).symm.trans ((SimpleClass.of_eq_iff.mpr ⟨v⟩).trans (SimpleClass.of_rep _))

omit [Fintype (SimpleClass C)] in
/-- The two lifts of a simple have opposite pivotal dimensions, with the
positive lift equal to its canonical signed character coordinate. -/
theorem signedSimple_dimension (b : Bool) (j : Fin 3) :
    pivotalDimension ℂ (coverPivotal sd) ((simpleClasses sd) (b,e j)).rep =
      if b then -liftDimension sd e j else liftDimension sd e j := by
  let P := coverPivotal sd
  let t := comparison sd
  have iso : pivotalDimension ℂ P ((simpleClasses sd) (b,e j)).rep =
      pivotalDimension ℂ P (uniform t b (e j).rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover sd)).symm
      (pivotalDimension_iso P (signedRepIso t b (e j)))
  rw [iso, coverPivotal_dimension, uniform_component]
  change (FusionCenter.quantumDimensionLinear ℂ (e j).rep) (signScalar b • t.hom.app (e j).rep) = _
  rw [map_smul]
  cases b <;> simp [signScalar, t, liftDimension, quantumDimensionLinear, lift]

variable [Fintype (SimpleClass (Cover sd))]

omit [Fintype (SimpleClass C)] in
/-- Pairing positive and negative lifts doubles the squared norm of the
signed three-coordinate character. -/
theorem signedGlobalDimension :
    (∑ i : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) i.rep ^ 2) =
      2 * (liftDimension sd e ⬝ᵥ liftDimension sd e) := by
  let q : Bool × Fin 3 ≃ SimpleClass (Cover sd) :=
    (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd)
  have dim (b : Bool) (j) : pivotalDimension ℂ (coverPivotal sd) (q (b,j)).rep =
      if b then -liftDimension sd e j else liftDimension sd e j := signedSimple_dimension sd e b j
  rw [← Equiv.sum_comp q, Fintype.sum_prod_type]
  simp [dim, dotProduct, ← pow_two, two_mul]

variable [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

omit [Fintype (SimpleClass C)] in
/-- Pairing the six signed classes reduces every even center moment to half
the difference of the two normalized induction traces at each base label. -/
theorem signed_center_even_moment (n : ℕ) :
    let p := coverPivotal sd
    let h := coverPivotal_spherical sd
    let a := liftDimension sd e
    let v (b : Bool) (j : Fin 3) := normalizedInductionTrace p h n ((simpleClasses sd) (b,e j))
    (∑ z, centerWeight p z * centerTwistSquare p h z ^ n) =
      (∑ j, (a j / (a ⬝ᵥ a)) * (v false j - v true j)) / 2 := by
  intro p h a v
  let q : Bool × Fin 3 ≃ SimpleClass (Cover sd) :=
    (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd)
  have dim (b : Bool) (j) : pivotalDimension ℂ p (q (b,j)).rep =
      if b then -a j else a j := signedSimple_dimension sd e b j
  let D := ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep ^ 2
  have total : D = 2*(a ⬝ᵥ a) := signedGlobalDimension sd e
  rw [centerWeight_twistPower]
  change (∑ i : SimpleClass (Cover sd), (pivotalDimension ℂ p i.rep / D) *
    normalizedInductionTrace p h n i) = _
  rw [← Equiv.sum_comp q, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change (pivotalDimension ℂ p (q (true,j)).rep / D) * v true j +
      (pivotalDimension ℂ p (q (false,j)).rep / D) * v false j = _
  simp only [dim, Bool.false_eq_true, ite_false, ite_true, total, div_eq_mul_inv, mul_inv_rev]
  ring

end Signed

section Criterion
open scoped CatLib.SelfDualSphericalization.Cover
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- For a cubic self-dual category the signed field and the center measure
are canonical. The indicator and forced-sector identities imply the unique
cubic table up to exchange of its nontrivial labels. -/
theorem cubic_classification_of_indicator_sector (P : Parameters) (hc : P.IsCubic)
    (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let sd := selfDualSimples_of_table e hu ht
    let E := Cover sd
    letI : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass E)
    letI := fusionCategory_center ℂ E
    letI : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass (Center E))
    let p := coverPivotal sd
    let w := centerWeight p
    let θ := centerTwistSquare p (coverPivotal_spherical sd)
    let a := liftDimension sd e
    ∀ (ν : ℕ → Bool → Fin 3 → ℂ),
    (∀ r, 1 ≤ r → r ≤ 6 → ∀ b j, ν r b j ∈ indicatorField ℂ r) →
    (∀ r, 1 ≤ r → r ≤ 6 → ν r false 0 = 1 ∧ ν r true 0 = -1) →
    (∀ r, 1 ≤ r → r ≤ 6 →
      ∑ b, w b * θ b ^ r = (∑ j, (a j / (a ⬝ᵥ a)) * (ν r false j - ν r true j)) / 2) →
    ∀ (s : Finset (SimpleClass (Center E))), (∀ b ∈ s, θ b = 1) →
    ∀ (b' c' : ℤ), (b' : ℝ)/c' ≤ (P.b : ℝ)/P.c →
    ∑ b ∈ s, w b = ((1-2*(P.b : ℚ)/P.c + (1-2*(b' : ℚ)/c'))/2 : ℚ) →
    P.k = 1 ∧ P.l = 1 ∧ P.m + P.n = 1 := by
  intro sd E p w θ a ν field unit induction s support b' c' comparison mass
  let : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass E)
  let := fusionCategory_center ℂ E
  let : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center E))
  obtain ⟨norm, positive, torsion⟩ := centerMeasure_properties p (coverPivotal_spherical sd)
  exact (cubic_bound_of_signed_center_identities P (canonicalSignedCharacter sd e hu)
    (liftDimension_dot_ne_zero sd e) (liftDimensionField_eq_fp sd e hu P hc ht).2 w θ
    norm positive torsion ν field unit induction s support b' c' comparison mass).2 hc

/-- The cubic table is forced by cyclotomicity of the actual normalized
induction traces, the trace of the sign object, and the forced-sector mass. -/
theorem cubic_classification_of_induction_fields (P : Parameters) (hc : P.IsCubic)
    (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let sd := selfDualSimples_of_table e hu ht
    let E := Cover sd
    letI : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass E)
    letI := fusionCategory_center ℂ E
    letI : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass (Center E))
    let p := coverPivotal sd
    let h := coverPivotal_spherical sd
    let w := centerWeight p
    let θ := centerTwistSquare p h
    let ν (r : ℕ) (b : Bool) (j : Fin 3) := normalizedInductionTrace p h r ((simpleClasses sd) (b,e j))
    (∀ r, 1 ≤ r → r ≤ 6 → ∀ b j, ν r b j ∈ indicatorField ℂ r) →
    (∀ r, 1 ≤ r → r ≤ 6 → ν r true 0 = -1) →
    ∀ (s : Finset (SimpleClass (Center E))), (∀ b ∈ s, θ b = 1) →
    ∀ (b' c' : ℤ), (b' : ℝ)/c' ≤ (P.b : ℝ)/P.c →
    ∑ b ∈ s, w b = ((1-2*(P.b : ℚ)/P.c + (1-2*(b' : ℚ)/c'))/2 : ℚ) →
    P.k = 1 ∧ P.l = 1 ∧ P.m + P.n = 1 := by
  intro sd E p h w θ ν fields sign s support b' c' comparison mass
  let : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass E)
  let := fusionCategory_center ℂ E
  let : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center E))
  apply cubic_classification_of_indicator_sector P hc e hu ht ν fields _ _ s support b' c' comparison mass
  · intro r hr hr'
    refine ⟨?_, sign r hr hr'⟩
    dsimp only [ν]
    rw [signedSimple_positive_unit sd e hu, normalizedInductionTrace_unit]
  · exact fun r _ _ => signed_center_even_moment sd e r

end Criterion
end CatLib.RankThree
