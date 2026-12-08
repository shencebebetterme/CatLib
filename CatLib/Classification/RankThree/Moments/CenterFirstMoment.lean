module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Indicators.IndicatorSpherical
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.Classification.RankTwo.Center.CenterMaschke
public import CatLib.Classification.RankTwo.Center.CenterClassification
public import CatLib.Classification.RankThree.Moments.Moments

/-! # The first two normalized central moments

For a spherical complex fusion category the Gauss sum of the center is the
global dimension of the original category. This supplies the zeroth and
first prescribed moments in the rank-three estimates from the actual twists.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.RankTwo
open scoped ComplexConjugate
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem twistTrace_iso {X Y : Center C} (r : RibbonStructure (Center C)) (v : X ≅ Y) :
    ribbonTrace ℂ r X (r.θ.hom.app X) = ribbonTrace ℂ r Y (r.θ.hom.app Y) := by
  have hn : r.θ.hom.app X ≫ v.hom = v.hom ≫ r.θ.hom.app Y := (r.θ.hom.naturality v.hom).symm
  have he : v.inv ≫ r.θ.hom.app X ≫ v.hom = r.θ.hom.app Y := by rw [hn, v.inv_hom_id_assoc]
  exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm
    (he ▸ (r.trace_conjugate v (r.θ.hom.app X)).symm)

/-- The trace of a power of the ribbon twist on the central induction of a simple. -/
def inductionTwistTrace (r : RibbonStructure (Center C)) (i : SimpleClass C) (n : ℕ) : ℂ :=
  let X := (inductionAdjunction (C := C) ℂ).1.obj i.rep
  ribbonTrace ℂ r X ((End.of (r.θ.hom.app X) ^ n).asHom)

/-- At every order, the central Gauss sum equals the dimension-weighted sum
of the twist traces on the induced simples. -/
theorem center_gaussSum_pow (p : PivotalStructure C)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (n : ℕ) :
    ∑ b : SimpleClass (Center C), (ribbonTrace ℂ r b.rep (𝟙 b.rep))^2 * twistScalar ℂ r b ^ n =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep * inductionTwistTrace r i n := by
  classical
  let I := (inductionAdjunction (C := C) ℂ).1
  let m (i : SimpleClass C) (b : SimpleClass (Center C)) : ℂ := restrictionCoeff ℂ (Center.forget C) i b
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  let z (b : SimpleClass (Center C)) := ribbonTrace ℂ r b.rep (𝟙 b.rep)
  let τ (b : SimpleClass (Center C)) := twistScalar ℂ r b
  let t (i : SimpleClass C) := ribbonTrace ℂ r (I.obj i.rep) ((End.of (r.θ.hom.app (I.obj i.rep)) ^ n).asHom)
  have zd (b) : z b = ∑ i, m i b * d i := (centerDimension_eq_pivotalDimension p r ht b.rep).trans
    (pivotalDimension_sum_simples ℂ p _)
  have tr (i) : t i = ∑ b, m i b * τ b ^ n * z b := by
    have ht' := ribbonTrace_twist_pow ℂ r (I.obj i.rep) n
    have eq (b : SimpleClass (Center C)) :
        (Module.finrank ℂ (b.rep ⟶ I.obj i.rep) : ℂ) = m i b :=
      congrArg Nat.cast (adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2 i b)
    simpa only [eq] using ht'
  change ∑ b, (z b)^2 * τ b ^ n = ∑ i, d i * t i
  calc
    _ = ∑ b, ∑ i, d i * (m i b * τ b ^ n * z b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [pow_two, congrArg (· * z b) (zd b), Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, d i * t i := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← tr]

omit [Fintype (SimpleClass (Center C))] in
/-- Every power of the twist has trace equal to the global dimension on
the induction of the unit. -/
theorem inductionTwistTrace_unit (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) (n : ℕ) :
    inductionTwistTrace r (fusionUnitClass ℂ) n =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
  let I := (inductionAdjunction (C := C) ℂ).1
  let u := fusionUnitClass (C := C) ℂ
  let e := I.mapIso (fusionUnitClassRepIso (C := C) ℂ)
  have hu : r.θ.hom.app (I.obj (𝟙_ C)) = 𝟙 _ :=
    twist_induced_unit p _ ht (inductionAdjunction (C := C) ℂ).2
  have hx : r.θ.hom.app (I.obj u.rep) = 𝟙 _ := by
    apply (cancel_mono e.hom).mp
    have q := (r.θ.hom.naturality e.hom).symm
    simpa only [Functor.id_map, hu, Category.comp_id, Category.id_comp] using q
  have trace := (twistTrace_iso r e).trans (induction_twistTrace_unit p h r ht)
  change ribbonTrace ℂ r (I.obj u.rep) ((End.of (r.θ.hom.app (I.obj u.rep)) ^ n).asHom) = _
  rw [hx] at trace ⊢
  change ribbonTrace ℂ r (I.obj u.rep) (((1 : End (I.obj u.rep)) ^ n).asHom) = _
  rw [one_pow]
  exact trace

/-- The Gauss sum of the actual ribbon center is the unnormalized global
dimension of the spherical base category. -/
theorem center_gaussSum (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) :
    ∑ b : SimpleClass (Center C), (ribbonTrace ℂ r b.rep (𝟙 b.rep))^2 * twistScalar ℂ r b =
      ∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep)^2 := by
  classical
  let u := fusionUnitClass (C := C) ℂ
  let I := (inductionAdjunction (C := C) ℂ).1
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  let t (i : SimpleClass C) := ribbonTrace ℂ r (I.obj i.rep) (r.θ.hom.app (I.obj i.rep))
  have tu : t u = ∑ i, d i ^ 2 :=
    (twistTrace_iso r (I.mapIso (fusionUnitClassRepIso (C := C) ℂ))).trans (induction_twistTrace_unit p h r ht)
  have tzero (i : SimpleClass C) (hi : i ≠ u) : t i = 0 := by
    have e := induction_twistTrace_zero_of_hom_zero p h r ht i.rep (by
      intro f
      by_contra hf
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
      have : IsIso f := (isIso_iff_nonzero f).mpr hf
      exact hi (by simpa [u, fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩))
    exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm e).trans (map_zero _)
  have du : d u = 1 := (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have eq := center_gaussSum_pow p r ht 1
  simp only [pow_one, inductionTwistTrace] at eq
  refine eq.trans ?_
  change ∑ i, d i * t i = ∑ i, d i ^ 2
  rw [Finset.sum_eq_single u, du, one_mul, tu]
  · intro i _ hi
    rw [tzero i hi, mul_zero]
  · simp

/-- The nonnegative weights given by squared central dimensions have total
mass one and first real twist moment equal to the inverse global dimension. -/
theorem center_moment_zero_one (p : PivotalStructure C) (h : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist) :
    let D := ∑ i : SimpleClass C, (pivotalDimension ℂ p i.rep).re ^ 2
    let w := fun b : SimpleClass (Center C) => (ribbonTrace ℂ r b.rep (𝟙 b.rep)).re ^ 2 / D ^ 2
    let c := fun b : SimpleClass (Center C) => (twistScalar ℂ r b).re
    0 < D ∧ (∀ b, 0 ≤ w b) ∧ moment w c 0 = 1 ∧ moment w c 1 = 1 / D := by
  classical
  intro D w c
  let dt (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  let z (b : SimpleClass (Center C)) := ribbonTrace ℂ r b.rep (𝟙 b.rep)
  have dr (i) : ((dt i).re : ℂ) = dt i := Complex.conj_eq_iff_re.mp (sphericalDimension_real p h i.rep)
  have zr (b) : ((z b).re : ℂ) = z b := by
    apply Complex.conj_eq_iff_re.mp
    dsimp only [z]
    rw [centerDimension_eq_pivotalDimension p r ht]
    exact sphericalDimension_real p h _
  have dc : (D : ℂ) = ∑ i, dt i ^ 2 := by
    change (↑(∑ i, (dt i).re ^ 2) : ℂ) = _
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, dr]
  have dpos : 0 < D := by
    apply Finset.sum_pos' (fun i _ => sq_nonneg _)
    refine ⟨fusionUnitClass ℂ, Finset.mem_univ _, ?_⟩
    have one : dt (fusionUnitClass ℂ) = 1 :=
      (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
    change 0 < (dt _).re ^ 2
    simp [one]
  have hzero : ∑ b, (z b).re ^ 2 = D ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, zr, dc]
    exact center_ribbon_globalDimension_square p r ht
      (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (h i.rep).symm)
  have hone : ∑ b, (z b).re ^ 2 * c b = D := by
    have eq : ∑ b, z b ^ 2 * twistScalar ℂ r b = (D : ℂ) := (center_gaussSum p h r ht).trans dc.symm
    have eq' (b) : (z b ^ 2 * twistScalar ℂ r b).re = (z b).re ^ 2 * c b := by
      conv_lhs => rw [← zr b, ← Complex.ofReal_pow]
      exact Complex.re_ofReal_mul _ _
    simpa only [Complex.re_sum, eq', Complex.ofReal_re] using congrArg Complex.re eq
  refine ⟨dpos, fun b => div_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · change ∑ b, ((z b).re ^ 2 / D ^ 2) * 1 = 1
    simp only [mul_one, ← Finset.sum_div, hzero, div_self (pow_ne_zero _ dpos.ne')]
  · change ∑ b, ((z b).re ^ 2 / D ^ 2) * c b = 1 / D
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hone]
    field_simp

end CatLib.RankThree
