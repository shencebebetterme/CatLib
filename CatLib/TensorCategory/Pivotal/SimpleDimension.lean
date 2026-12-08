module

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
def scaleIso {X Y : C} (f : X ≅ Y) (c : k) (hc : c ≠ 0) : X ≅ Y where
  hom := c • f.hom
  inv := c⁻¹ • f.inv
  hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc]
  inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc]

include k in
def simpleDoubleDualIso [Fintype (SimpleClass C)] (i : SimpleClass C) : i.rep ≅ (doubleDual C).obj i.rep := by
  let := simple_rightDual k i.rep
  let j := fusionDualClass k i
  let := simple_rightDual k j.rep
  let e : j.rep ≅ (i.repᘁ : C) := SimpleClass.repOfIso _
  let e' : (fusionDualClass k j).rep ≅ (j.repᘁ : C) := SimpleClass.repOfIso _
  exact eqToIso (congrArg SimpleClass.rep (fusionDualClass_involutive k i).symm) ≪≫ e' ≪≫ (dualIso e).symm

/-- Squared norms of simple objects are independent of the choice of
comparison with the double dual. -/
theorem squaredNormOfIso_independent {X : C} [Simple X] (s t : X ≅ (doubleDual C).obj X) :
    squaredNormOfIso k s = squaredNormOfIso k t := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (s.hom ≫ t.inv)
  have ht : c • t.hom = s.hom := by simpa [Linear.smul_comp] using hc =≫ t.hom
  have hn : c ≠ 0 := by
    intro h
    apply id_nonzero X
    rw [← s.hom_inv_id, ← ht, h, zero_smul, Limits.zero_comp]
  have he : scaleIso k t c hn = s := Iso.ext ht
  rw [← he]
  change (quantumDimensionLinear k X) (c • t.hom) *
    (quantumDimensionLinear k (Xᘁ : C)) (rightAdjointMate (c⁻¹ • t.inv)) =
      (quantumDimensionLinear k X) t.hom * (quantumDimensionLinear k (Xᘁ : C)) (rightAdjointMate t.inv)
  rw [show rightAdjointMate (c⁻¹ • t.inv) = c⁻¹ • rightAdjointMate t.inv by simp [rightAdjointMate],
    map_smul, map_smul]
  simp [smul_eq_mul, mul_mul_mul_comm, hn]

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
theorem exists_balanced_simple [Fintype (SimpleClass C)] (i : SimpleClass C) :
    ∃ s : i.rep ≅ (doubleDual C).obj i.rep, Balanced s := by
  let e := simpleDoubleDualIso k i
  let := simple_rightDual k i.rep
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
  change quantumDimensionLinear k i.rep (c • e.hom) =
    quantumDimensionLinear k (i.repᘁ : C) (rightAdjointMate (c⁻¹ • e.inv))
  rw [show rightAdjointMate (c⁻¹ • e.inv) = c⁻¹ • rightAdjointMate e.inv by simp [rightAdjointMate],
    map_smul, map_smul]
  change c * a = c⁻¹ * b
  field_simp [hn]
  linear_combination -(div_eq_iff ha).mp hc.symm

omit [IsAlgClosed k] in
/-- With a balanced comparison, the squared norm is the square of its trace. -/
theorem squaredNorm_of_balanced {X : C} {s : X ≅ (doubleDual C).obj X} (h : Balanced s) :
    squaredNormOfIso k s = (quantumDimension k s.hom)^2 := by
  unfold squaredNormOfIso quantumDimension
  rw [← h, pow_two]



end CatLib.FusionCenter
