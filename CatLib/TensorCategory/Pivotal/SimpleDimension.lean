/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module
public import CatLib.TensorCategory.LeftRightDual
public import CatLib.TensorCategory.QuantumTrace.Scalar

public import CatLib.CategoryTheory.Linear.ScaleIso
public import CatLib.TensorCategory.Pivotal.PivotalTensor
public import CatLib.TensorCategory.Pivotal.SimpleTrace

/-! # Squared norms and balanced comparisons on simple objects -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
/-- The scalar quantum trace is linear in its input morphism. -/
def quantumDimensionLinear (X : C) : (X ⟶ (doubleDual C).obj X) →ₗ[k] k where
  toFun := quantumDimension k
  map_add' f g := by
    unfold quantumDimension
    rw [← map_add]
    apply congrArg
    apply End.ext
    simp [leftQuantumTrace, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' z f := by
    change _ = z • quantumDimension k f
    unfold quantumDimension
    rw [← map_smul]
    apply congrArg
    apply End.ext
    simp [leftQuantumTrace, Linear.smul_comp, Linear.comp_smul]

omit [IsAlgClosed k] in
@[simp] theorem quantumDimensionLinear_apply {X : C} (f : X ⟶ (doubleDual C).obj X) :
    quantumDimensionLinear k X f = quantumDimension k f := rfl

omit [IsAlgClosed k] in
/-- A lift isomorphism transports the scalar quantum trace. -/
theorem quantumDimension_conjugate {X Y : C} (e : X ≅ Y)
    (x : X ⟶ (doubleDual C).obj X) (y : Y ⟶ (doubleDual C).obj Y)
    (h : e.hom ≫ y = x ≫ (doubleDual C).map e.hom) :
    quantumDimension k x = quantumDimension k y := by
  unfold quantumDimension
  apply congrArg
  have hx : x = e.hom ≫ e.inv ≫ x := by simp
  rw [hx, leftQuantumTrace_cyclic, Category.assoc, ← h]
  simp

/-- Multiplying an isomorphism by a nonzero scalar. -/
def scaleIso {X Y : C} (f : X ≅ Y) (c : k) (hc : c ≠ 0) : X ≅ Y :=
  scaleIsoByUnit (Units.mk0 c hc) f

/-- Choose a comparison for each simple class. The existence argument
works over any ground field and needs no enumeration of the classes. -/
def simpleDoubleDualIso (i : SimpleClass C) : i.rep ≅ (doubleDual C).obj i.rep := by
  let := AdmitsMultifusion.ofExisting k C
  exact (TensorCategory.nonempty_iso_rightDual_rightDual k i.rep).some

/-- Squared norms of simple objects are independent of the choice of
comparison with the double dual. -/
theorem squaredNormOfIso_independent {X : C} [Simple X] (s t : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso k s = squaredNormOfIso k t := by
  exact squaredNormOfIso_independent_of_scalar k s t

theorem categoricalDimOfIso_independent
    (s t : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso k s = categoricalDimOfIso k t := by
  classical
  unfold categoricalDimOfIso
  exact Finset.sum_congr rfl fun i _ => squaredNormOfIso_independent k (s i) (t i)

/-- Balanced comparisons give the same quantum dimension after dualizing. -/
def Balanced {X : C} (s : X ≅ (doubleDual C).obj X) : Prop :=
  leftQuantumTrace s.hom = leftQuantumTrace (rightAdjointMate s.inv)

omit [Abelian C] [MonoidalPreadditive C] in
/-- In a balanced comparison the two oppositely oriented loops agree. -/
theorem Balanced.trace_eq {X : C} {e : X ≅ (doubleDual C).obj X} (h : Balanced e) :
    quantumTraceToDoubleDual e.hom = inverseQuantumTrace e.inv := by
  unfold quantumTraceToDoubleDual
  rw [inverseQuantumTrace_eq_mate, h]

omit [Abelian C] [MonoidalPreadditive C] in
theorem Balanced.dual {X : C} {s : X ≅ (doubleDual C).obj X} (hs : Balanced s) :
    Balanced (dualIso s).symm := by
  change leftQuantumTrace (rightAdjointMate s.inv) =
    leftQuantumTrace ((doubleDual C).map s.hom)
  exact hs.symm.trans (by simpa using leftQuantumTrace_cyclic s.hom (𝟙 _))

theorem simple_quantumDimension_ne_zero {X : C} [Simple X] (s : X ≅ (doubleDual C).obj X) :
    quantumDimension k s.hom ≠ 0 :=
  fun h => simple_leftQuantumTrace_ne_zero k X s
    ((map_eq_zero_iff _ (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective).mp h)

include k in
/-- Each simple object has a balanced comparison with its double dual. -/
theorem exists_balanced_simple (X : C) [Simple X] :
    ∃ s : X ≅ (doubleDual C).obj X, Balanced s := by
  let := AdmitsMultifusion.ofExisting k C
  let e := (TensorCategory.nonempty_iso_rightDual_rightDual k X).some
  let := simple_rightDual k X
  let a := quantumDimension k e.hom
  let b := quantumDimension k (rightAdjointMate e.inv)
  have ha : a ≠ 0 := simple_quantumDimension_ne_zero k e
  have hb : b ≠ 0 := simple_quantumDimension_ne_zero k (dualIso e).symm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (b / a) (by decide : 0 < 2)
  have hn : c ≠ 0 := by
    rintro rfl
    exact (div_ne_zero hb ha) (by simpa using hc.symm)
  refine ⟨scaleIso k e c hn, ?_⟩
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
  change quantumDimensionLinear k X (c • e.hom) =
    quantumDimensionLinear k (Xᘁ : C) (rightAdjointMate (c⁻¹ • e.inv))
  rw [show rightAdjointMate (c⁻¹ • e.inv) = c⁻¹ • rightAdjointMate e.inv by simp [rightAdjointMate],
    map_smul, map_smul]
  change c * a = c⁻¹ * b
  field_simp [hn]
  linear_combination -(div_eq_iff ha).mp hc.symm

omit [IsAlgClosed k] in
/-- With a balanced comparison, the squared norm is the square of its trace. -/
theorem squaredNorm_of_balanced {X : C} {s : X ≅ (doubleDual C).obj X} (h : Balanced s) :
    squaredNormOfIso k s = (quantumDimension k s.hom)^2 := by
  rw [squaredNormOfIso_eq]
  unfold quantumDimension
  rw [← h, pow_two]



end CatLib.FusionCenter
