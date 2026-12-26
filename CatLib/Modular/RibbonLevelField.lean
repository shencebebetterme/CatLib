/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:34:35 +08:00
-/
module

public import CatLib.Modular.ProjectiveCongruenceOver
public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.NumberTheory.IndicatorCyclotomicField
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Center.BraidedPairTwist
public import CatLib.FusionCategory.Center.DimensionComparison
import CatLib.QuantumTopology.ModularMatrices
import Canon.Lemmas.TensorCat.Cyclotomic

/-! # One cyclotomic field for all ribbon data

In the modular case use the twist level of the category itself. For a
premodular category, use the twist level of its spherical center. The
positive lift preserves the simple dimensions and twists. The balancing
formula then handles all Hopf links, including those of degenerate categories.
-/

public section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory IntermediateField
open scoped Classical IntermediateField
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "I" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "t" => twistScalar k r
local notation "N" => ribbonTwistLevelOver k r

/-- In the modular case the exact projective level suffices. -/
theorem sMatrix_mem_levelField (hm : r.IsModular k) (i j : I) :
    r.sMatrix k i j ∈ indicatorValueField k N := by
  let := BraidedFusionCategory.ofExisting k C
  let := Fintype.ofEquiv _ (QuantumTopology.labels C)
  have h := ((QuantumTopology.modularCriterion k r).mpr hm).sMatrix_mem_adjoin k
    (QuantumTopology.labels C i) (QuantumTopology.labels C j)
  rw [QuantumTopology.entry, ← TensorCat.twistMatrix, QuantumTopology.twistOrder,
    orderOf_twistMatrix_over] at h
  exact h

theorem ribbonDimension_mem_levelField (hm : r.IsModular k) (i : I) : d i ∈ indicatorValueField k N := by
  rw [← sMatrix_vacuum_over k r i]
  exact sMatrix_mem_levelField k r hm _ _

theorem twistScalar_mem_levelField (i : I) : t i ∈ indicatorValueField k N :=
  subset_adjoin ℚ _ ((ribbonTwistLevelOver_dvd_iff k r N).mp dvd_rfl i)

/-- A common bound on the dimensions and twists puts both Gauss sums
and every Hopf link in the same finite cyclotomic extension. -/
theorem ribbonData_mem_of_period {n : ℕ} (level : N ∣ n)
    (dim : ∀ i : I, d i ∈ indicatorValueField k n) :
    (∀ i j : I, r.sMatrix k i j ∈ indicatorValueField k n) ∧
      positiveGaussSum k r ∈ indicatorValueField k n ∧
      negativeGaussSum k r ∈ indicatorValueField k n := by
  let K := indicatorValueField k n
  have twist (i : I) : t i ∈ K := subset_adjoin ℚ _ ((ribbonTwistLevelOver_dvd_iff k r n).mp level i)
  have moment := integerGaussSumOver_mem k r K.toSubfield twist
    (fun i => by rw [sq]; exact K.mul_mem (dim i) (dim i))
  rw [← integerGaussSumOver_one, ← integerGaussSumOver_neg_one]
  refine ⟨?_, moment 1, moment (-1)⟩
  intro i j
  have nz : t i * t j ≠ 0 := mul_ne_zero (Vafa.twistUnit k r i).ne_zero (Vafa.twistUnit k r j).ne_zero
  rw [← mul_div_cancel_left₀ (r.sMatrix k i j) nz, sMatrix_balancing_sum_over]
  refine K.div_mem (K.sum_mem ?_) (K.mul_mem (twist i) (twist j))
  intro l _
  rw [ribbonTrace_id_eq_ribbonSimpleDimensionOver]
  exact K.mul_mem (K.mul_mem (K.natCast_mem _) (twist l)) (dim l)

omit [Fintype (SimpleClass C)] in
/-- The positive central lift of a simple object is simple and has the
same twist scalar and spherical dimension. -/
theorem positiveLift_data (i : I) :
    letI := FusionCategory.center k C
    let u := ribbonCenterOfSpherical k r.toBraidingTwist.toPivotal r.isSpherical
    ∃ j : SimpleClass (Center C), twistScalar k u j = t i ∧
      ribbonSimpleDimensionOver k u j = d i := by
  let := FusionCategory.center k C
  let p := r.toBraidingTwist.toPivotal
  let u := ribbonCenterOfSpherical k p r.isSpherical
  let Y := (Center.ofBraided C).obj i.rep
  let : Simple ((Center.forget C).obj Y) := inferInstanceAs (Simple i.rep)
  let : Simple Y := (Center.forget C).simple_of_simple_obj Y
  have hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  refine ⟨SimpleClass.of Y, ?_, ?_⟩
  · apply smul_left_injective k (id_nonzero i.rep)
    exact (congrArg Center.Hom.f (Vafa.twist_of_simple k u Y)).trans
      ((positiveBraidedLift_twist p r (fun _ => rfl) u hu i.rep).trans (twistScalar_smul_id k r i).symm)
  · rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver, centerDimension_eq_pivotalDimension_over k p u hu]
    exact congrArg (TensorCategory.unitEndEquiv C k).symm
      (pivotalDimension_iso p ((Center.forget C).mapIso (SimpleClass.repOfIso Y)))

/-- The center level is a period already for the twists downstairs. -/
theorem centerLevel_data :
    letI := FusionCategory.center k C
    letI := SimpleClass.fintype k (Center C)
    let u := ribbonCenterOfSpherical k r.toBraidingTwist.toPivotal r.isSpherical
    N ∣ ribbonTwistLevelOver k u ∧
      ∀ i : I, d i ∈ indicatorValueField k (ribbonTwistLevelOver k u) := by
  let := FusionCategory.center k C
  let := SimpleClass.fintype k (Center C)
  let u := ribbonCenterOfSpherical k r.toBraidingTwist.toPivotal r.isSpherical
  have hu := centerRibbon_isModular_over k r.toBraidingTwist.toPivotal r.isSpherical
  constructor
  · apply (ribbonTwistLevelOver_dvd_iff k r _).mpr
    intro i
    obtain ⟨j,hj,_⟩ := positiveLift_data k r i
    rw [← hj]
    exact (ribbonTwistLevelOver_dvd_iff k u _).mp dvd_rfl j
  · intro i
    obtain ⟨j,_,hj⟩ := positiveLift_data k r i
    rw [← hj]
    exact ribbonDimension_mem_levelField k u hu j

/-- A single finite extension contains the entire sequence of higher
Gauss sums. One can use any multiple of the period that accounts for the
simple dimensions. -/
theorem integerGaussSumOver_mem_of_period {n : ℕ} (level : N ∣ n)
    (dim : ∀ i : I, d i ∈ indicatorValueField k n) (m : ℤ) :
    integerGaussSumOver k r m ∈ indicatorValueField k n :=
  integerGaussSumOver_mem k r (indicatorValueField k n).toSubfield
    (fun i => subset_adjoin ℚ _ ((ribbonTwistLevelOver_dvd_iff k r n).mp level i))
    (fun i => by rw [sq]; exact (indicatorValueField k n).mul_mem (dim i) (dim i)) m

theorem integerGaussSumOver_mem_levelField (hm : r.IsModular k) (m : ℤ) :
    integerGaussSumOver k r m ∈ indicatorValueField k N :=
  integerGaussSumOver_mem_of_period k r dvd_rfl (ribbonDimension_mem_levelField k r hm) m

theorem integerGaussSumOver_mem_centerLevelField (m : ℤ) :
    letI := FusionCategory.center k C
    letI := SimpleClass.fintype k (Center C)
    let u := ribbonCenterOfSpherical k r.toBraidingTwist.toPivotal r.isSpherical
    integerGaussSumOver k r m ∈ indicatorValueField k (ribbonTwistLevelOver k u) := by
  obtain ⟨level,dim⟩ := centerLevel_data k r
  exact integerGaussSumOver_mem_of_period k r level dim m

/-- All the data of a premodular category lie in a single cyclotomic
field over the rationals, in any algebraically closed field of characteristic zero. -/
theorem ribbonData_cyclotomic :
    ∃ (n : ℕ) (ζ : k), 0 < n ∧ IsPrimitiveRoot ζ n ∧ N ∣ n ∧
      (∀ i : I, t i ∈ ℚ⟮ζ⟯ ∧ d i ∈ ℚ⟮ζ⟯) ∧
      (∀ i j : I, r.sMatrix k i j ∈ ℚ⟮ζ⟯) ∧
      positiveGaussSum k r ∈ ℚ⟮ζ⟯ ∧ negativeGaussSum k r ∈ ℚ⟮ζ⟯ := by
  let := FusionCategory.center k C
  let := SimpleClass.fintype k (Center C)
  let u := ribbonCenterOfSpherical k r.toBraidingTwist.toPivotal r.isSpherical
  let n := ribbonTwistLevelOver k u
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  obtain ⟨level,dim⟩ := centerLevel_data k r
  refine ⟨n,ζ,ribbonTwistLevelOver_pos k u,hζ,level,?_⟩
  rw [← indicatorValueField_eq_adjoin_root hζ]
  exact ⟨fun i => ⟨subset_adjoin ℚ _ ((ribbonTwistLevelOver_dvd_iff k r _).mp level i),dim i⟩,
    ribbonData_mem_of_period k r level dim⟩

end CatLib.FusionCenter
