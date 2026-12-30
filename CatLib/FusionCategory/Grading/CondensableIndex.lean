/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:03:09 +08:00
-/
module

public import CatLib.FusionCategory.CondensableIndex
public import CatLib.FusionCategory.Grading.CondensableDegrees
public import CatLib.FusionCategory.Grading.DegreeSupport
public import CatLib.FusionCategory.Grading.SequentialDegrees
public import CatLib.FusionCategory.Grading.IndexDivisibility

/-! # A graded factorization of the index of an étale extension

The index is the product of the relative order of the support groups
and the ratio of the neutral weights. Both factors multiply along a
tower. The second factor is an algebraic integer and is either one or
at least two. No faithfulness or finiteness of the grading is imposed.
-/

@[expose] public section
noncomputable section
namespace CatLib.CondensableAlgebraClass
open CategoryTheory MonoidalCategory LocalModules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 5800
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading k C G)
    {x y z : CondensableAlgebraClass k C}

def degreeIndex (γ : FusionGrading k C G) (x y : CondensableAlgebraClass k C) : ℕ :=
  (degreeSupport γ x).relIndex (degreeSupport γ y)

def neutralIndex (γ : FusionGrading k C G) (x y : CondensableAlgebraClass k C) : ℝ :=
  componentWeight γ 1 y / componentWeight γ 1 x

theorem degreeIndex_mul (h : x ≤ y) (t : y ≤ z) :
    degreeIndex γ x y * degreeIndex γ y z = degreeIndex γ x z :=
  Subgroup.relIndex_mul_relIndex _ _ _ ((degreeSupport γ).monotone h) ((degreeSupport γ).monotone t)

theorem neutralIndex_mul (x y z : CondensableAlgebraClass k C) :
    neutralIndex γ x y * neutralIndex γ y z = neutralIndex γ x z := by
  rw [neutralIndex,neutralIndex,neutralIndex,mul_comm,
    div_mul_div_cancel₀ (zero_lt_one.trans_le (one_le_componentWeight_one γ y)).ne']

theorem degreeIndex_eq_one_iff (h : x ≤ y) :
    degreeIndex γ x y = 1 ↔ degreeSupport γ x = degreeSupport γ y := by
  rw [degreeIndex,Subgroup.relIndex_eq_one]
  exact ⟨((degreeSupport γ).monotone h).antisymm,fun e => e.ge⟩

theorem degreeIndex_mul_card (h : x ≤ y) :
    degreeIndex γ x y * Nat.card (degreeSupport γ x) = Nat.card (degreeSupport γ y) := by
  simpa only [degreeIndex,inf_eq_left.mpr ((degreeSupport γ).monotone h)] using
    (degreeSupport γ x).relIndex_mul_card (degreeSupport γ y)

theorem degreeIndex_pos (h : x ≤ y) : 0 < degreeIndex γ x y := by
  let := finite_degreeSupport γ y
  exact Nat.pos_of_mul_pos_right ((degreeIndex_mul_card γ h).symm ▸ Nat.card_pos)

theorem one_le_neutralIndex (h : x ≤ y) : 1 ≤ neutralIndex γ x y :=
  (one_le_div (zero_lt_one.trans_le (one_le_componentWeight_one γ x))).mpr
    ((componentWeight γ 1).monotone h)

theorem fpIndex_eq_degreeIndex_mul_neutralIndex (h : x ≤ y) :
    x.fpIndex y = degreeIndex γ x y * neutralIndex γ x y := by
  let := finite_degreeSupport γ x
  have p : (Nat.card (degreeSupport γ x) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [fpIndex,fpDim_eq_support_mul_weight γ x,fpDim_eq_support_mul_weight γ y,
    ← degreeIndex_mul_card γ h,Nat.cast_mul,neutralIndex]
  rw [mul_assoc,mul_div_assoc,mul_div_mul_left _ _ p]

theorem degreeIndex_le_fpIndex (h : x ≤ y) : (degreeIndex γ x y : ℝ) ≤ x.fpIndex y := by
  rw [fpIndex_eq_degreeIndex_mul_neutralIndex γ h]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_neutralIndex γ h)

section Extension
variable {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    [(ha.degreeSupport γ).Normal] (f : A ⟶ B) [IsMonHom f]

/-- The neutral factor is the neutral dimension of the relative algebra. -/
theorem neutralIndex_of :
    letI := ha.1.1
    letI := hb.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    letI := SimpleClass.fintype k (LocalModules A)
    neutralIndex γ (of ha) (of hb) =
      fusionFPDim k ((ha.localGrading γ).homogeneousPart 1 (fromExtension f).X).obj := by
  let := ha.1.1
  let := hb.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let := SimpleClass.fintype k (LocalModules A)
  have q := ha.fpDim_local_graded_carrier γ 1 (fromExtension f).X
  rw [map_one] at q
  rw [neutralIndex,componentWeight_of,componentWeight_of,
    div_eq_iff (zero_lt_one.trans_le (ha.one_le_neutral_fpDim γ)).ne',mul_comm]
  exact q

/-- The relative support is the image of the larger support in the
quotient grading group. -/
theorem degreeSupport_fromExtension :
    letI := ha.1.1
    letI := hb.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    letI := SimpleClass.fintype k (LocalModules A)
    (fromExtension_connectedEtale k A f hb).degreeSupport (ha.localGrading γ) =
      (hb.degreeSupport γ).map (QuotientGroup.mk' (ha.degreeSupport γ)) := by
  let := ha.1.1
  let := hb.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let := SimpleClass.fintype k (LocalModules A)
  let : Fact (IsConnectedEtaleAlgebraObject k A) := ⟨ha⟩
  let : Fact (connectedEtale k (LocalModules A) (fromExtension f)) :=
    ⟨fromExtension_connectedEtale k A f hb⟩
  have e := Sequential.ambientEtale k A (fromExtension f)
  have p : e.degreeSupport γ = hb.degreeSupport γ := by
    ext g
    rw [e.mem_degreeSupport γ,hb.mem_degreeSupport γ]
    rfl
  rw [← p]
  exact (Sequential.relative_degreeSupport k A (fromExtension f) γ).symm

theorem degreeIndex_of :
    letI := ha.1.1
    letI := hb.1.1
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    letI := SimpleClass.fintype k (LocalModules A)
    degreeIndex γ (of ha) (of hb) =
      Nat.card ((fromExtension_connectedEtale k A f hb).degreeSupport (ha.localGrading γ)) := by
  let := ha.1.1
  let := hb.1.1
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let := SimpleClass.fintype k (LocalModules A)
  rw [degreeSupport_fromExtension γ ha hb f,degreeIndex,degreeSupport_of,degreeSupport_of,
    ← Subgroup.relIndex_ker,QuotientGroup.ker_mk']

end Extension

theorem componentWeight_onSupport (x : CondensableAlgebraClass k C) :
    componentWeight γ.onSupport 1 x = componentWeight γ 1 x := by
  refine Quotient.inductionOn x ?_
  intro A
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  change componentWeight γ.onSupport 1 (of ha) = componentWeight γ 1 (of ha)
  rw [componentWeight_of,componentWeight_of,γ.onSupport.homogeneousPart_fpDim,γ.homogeneousPart_fpDim]
  simp_rw [γ.onSupport_degree_eq_one]

theorem neutralIndex_onSupport (x y : CondensableAlgebraClass k C) :
    neutralIndex γ.onSupport x y = neutralIndex γ x y := by
  simp only [neutralIndex,componentWeight_onSupport]

private theorem neutralIndex_properties (h : x ≤ y) :
    IsIntegral ℤ (neutralIndex γ x y) ∧ (neutralIndex γ x y = 1 ∨ 2 ≤ neutralIndex γ x y) := by
  rw [← neutralIndex_onSupport γ x y]
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro A B h
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  let := ha.1.1
  let := hb.1.1
  let := braidedFusion k A.obj.X ha
  let := (braidedFusion k A.obj.X ha).rigid
  let := SimpleClass.fintype k (LocalModules A.obj.X)
  obtain ⟨f,hf⟩ := (of_le_of_iff ha hb).mp h
  let := ha.degreeSupport_normal γ.onSupport γ.onSupport_faithful
  have e := neutralIndex_of γ.onSupport ha hb f
  change IsIntegral ℤ (neutralIndex γ.onSupport (of ha) (of hb)) ∧
    (neutralIndex γ.onSupport (of ha) (of hb) = 1 ∨ 2 ≤ neutralIndex γ.onSupport (of ha) (of hb))
  rw [e]
  refine ⟨fusionFPDim_isIntegral k _,?_⟩
  rcases (fromExtension_connectedEtale k A.obj.X f hb).neutral_unit_or_two
      (ha.localGrading γ.onSupport) with ⟨⟨u⟩⟩ | q
  · exact Or.inl ((fusionFPDim_iso k u).trans (fusionFPDim_unit k))
  · exact Or.inr q

theorem neutralIndex_isIntegral (h : x ≤ y) : IsIntegral ℤ (neutralIndex γ x y) :=
  (neutralIndex_properties γ h).1

theorem neutralIndex_gap (h : x ≤ y) :
    neutralIndex γ x y = 1 ∨ 2 ≤ neutralIndex γ x y := (neutralIndex_properties γ h).2

theorem fpIndex_degree_gap (h : x ≤ y) :
    x.fpIndex y = degreeIndex γ x y ∨ 2 * (degreeIndex γ x y : ℝ) ≤ x.fpIndex y := by
  rw [fpIndex_eq_degreeIndex_mul_neutralIndex γ h]
  rcases neutralIndex_gap γ h with e | q
  · exact Or.inl (by rw [e,mul_one])
  · rw [mul_comm (2 : ℝ)]
    exact Or.inr (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _))

theorem degreeIndex_dvd (h : x ≤ y) {n : ℕ} (eq : x.fpIndex y = n) :
    degreeIndex γ x y ∣ n := by
  apply dvd_of_integral_natCast_div (K := ℝ) (degreeIndex_pos γ h).ne'
  rw [← eq,fpIndex_eq_degreeIndex_mul_neutralIndex γ h,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (degreeIndex_pos γ h).ne')]
  exact neutralIndex_isIntegral γ h

/-- When both dimensions are natural numbers the support index also
divides their integer quotient. -/
theorem degreeIndex_mul_fpDim_dvd (h : x ≤ y) {m n : ℕ} (a : x.fpDim = m) (b : y.fpDim = n) :
    m * degreeIndex γ x y ∣ n := by
  obtain ⟨q,e⟩ := fpDim_dvd h a b
  have p := x.fpDim_pos.ne'
  rw [a] at p
  have i : x.fpIndex y = q := by
    rw [fpIndex,a,b,e,Nat.cast_mul,mul_div_cancel_left₀ _ p]
  rw [e]
  exact Nat.mul_dvd_mul_left m (degreeIndex_dvd γ h i)

end CatLib.CondensableAlgebraClass
