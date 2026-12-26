/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:45:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.TensorCategory.Semisimple.TensorSupport
public import CatLib.TensorCategory.Semisimple.Grading
public import CatLib.FusionRing.Grading.Subgroups

/-! # Tensor Serre subcategories above the adjoint subcategory

For a semisimple tensor category, simple support identifies tensor Serre
subcategories with closed sets of basis labels. The adjoint construction
on either side agrees, so the correspondence restricts to the intervals
above the adjoint subcategory and the adjoint subring (EGNO 4.14.5–7).
Only the support of each individual object has to be finite.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Dual
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] {S : Set (SimpleClass C)}
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Dual closure on representatives extends to arbitrary semisimple objects. -/
theorem simpleSupport.rightDual_of_reps {X : C}
    (sx : IsFiniteSemisimple X) (hx : simpleSupport S X)
    (test : ∀ i ∈ S, simpleSupport S (i.repᘁ : C)) : simpleSupport S (Xᘁ : C) := by
  obtain ⟨n, v, ⟨e⟩⟩ := sx.exists_rep_decomposition
  let r := hasRightDualOfBiproduct (fun i => (v i).rep) e
  apply (simpleSupport S).prop_of_mono (rightDualIso (RightRigidCategory.rightDual X).exact r.exact).hom
  exact simpleSupport.biproduct S (fun i => ((v i).repᘁ : C)) fun i =>
    test _ (simpleSupport.mem_of_decomposition S hx v e i)

end Dual

/-- The intermediate Serre tensor subcategories in EGNO 4.14.7. -/
abbrev TensorSerreOverAdjoint (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C]
    [RigidCategory C] :=
  {P : ObjectProperty C // IsTensorSubcategory P ∧ P.IsSerreClass ∧ adjointSubcategory ⊤ ≤ P}

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] (ss : ∀ X : C, IsFiniteSemisimple X)

local notation "B" => semisimpleBasedRingData k ss

/-- Unit support is detected by nonzero maps from the simple representatives. -/
theorem GrothendieckRing.semisimple_unit_coeff_ne_zero_iff (i : SimpleClass C) :
    (B).basis.repr 1 i ≠ 0 ↔ ∃ f : i.rep ⟶ 𝟙_ C, f ≠ 0 := by
  change coordinates k (1 : GrothendieckRing C) i ≠ 0 ↔ _
  rw [← of_unit, coordinates_hom k ss, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero]
  exact Module.finrank_pos_iff_exists_ne_zero

/-- The representative of the dual label is isomorphic to the dual representative. -/
def GrothendieckRing.semisimpleDualRepIso (i : SimpleClass C) :
    ((B).dual i).rep ≅ (i.repᘁ : C) :=
  letI := AdmitsMultitensor.ofExisting k C
  ((SimpleClass.dual_eq_iff k i _).mp rfl).some.symm

/-- The support of the based product with the dual gives the constituents
of the categorical generator of the adjoint subcategory. -/
theorem GrothendieckRing.semisimple_coeff_dual_ne_zero_iff (i l : SimpleClass C) :
    (B).coeff i ((B).dual i) l ≠ 0 ↔ ∃ f : l.rep ⟶ i.rep ⊗ i.repᘁ, f ≠ 0 := by
  let d := whiskerLeftIso i.rep (semisimpleDualRepIso k ss i)
  apply (composition_coeff_ne_zero_iff k ss i ((B).dual i) l).trans
  exact ⟨fun ⟨f,hf⟩ => ⟨f ≫ d.hom, fun h => hf ((cancel_mono d.hom).mp (by simpa using h))⟩,
    fun ⟨f,hf⟩ => ⟨f ≫ d.inv, fun h => hf ((cancel_mono d.inv).mp (by simpa using h))⟩⟩

/-- The labels of a tensor subcategory form a closed support in the based ring. -/
theorem IsTensorSubcategory.isClosedSupport {P : ObjectProperty C} (hp : IsTensorSubcategory P) :
    (B).IsClosedSupport {i : SimpleClass C | P i.rep} where
  unit {i} hi := by
    obtain ⟨f, hf⟩ := (semisimple_unit_coeff_ne_zero_iff k ss i).mp hi
    let := mono_of_nonzero_from_simple hf
    exact hp.of_mono f hp.unit
  dual {i} hi := hp.of_mono (semisimpleDualRepIso k ss i).hom (hp.dual hi).2
  mul {i j l} hi hj hl := by
    obtain ⟨f, hf⟩ := (composition_coeff_ne_zero_iff k ss i j l).mp hl
    let := mono_of_nonzero_from_simple hf
    exact hp.of_mono f (hp.tensor hi hj)

/-- A closed set of labels determines a tensor subcategory. Right dual
closure gives left dual closure by semisimplicity (EGNO 4.8.1). -/
theorem simpleSupport.isTensor_of_isClosedSupport {S : Set (SimpleClass C)}
    (h : (B).IsClosedSupport S) : IsTensorSubcategory (simpleSupport S) := by
  let (i : SimpleClass C) := projective_of_semisimple ss i.rep
  refine ⟨fun i hi => h.unit ((semisimple_unit_coeff_ne_zero_iff k ss i).mpr hi),
    simpleSupport.biproduct S, ?_, ?_, ?_⟩
  · rintro X Y ⟨Z, i, p, hi, hp⟩ hy
    exact (simpleSupport S).prop_of_epi p ((simpleSupport S).prop_of_mono i hy)
  · intro X Y hx hy
    refine simpleSupport.tensor_of_reps (ss X) (ss Y) hx hy ?_
    intro i hi j hj l hl
    exact h.mul hi hj ((composition_coeff_ne_zero_iff k ss i j l).mpr hl)
  · intro X hx
    have hr : simpleSupport S (Xᘁ : C) := by
      apply simpleSupport.rightDual_of_reps (ss X) hx
      intro i hi
      exact (simpleSupport S).prop_of_mono (semisimpleDualRepIso k ss i).inv
        ((simpleSupport.rep_iff S _).mpr (h.dual hi))
    obtain ⟨e⟩ := semisimple_leftDual_iso_rightDual k ss X
    exact ⟨(simpleSupport S).prop_of_mono e.hom hr, hr⟩

/-- EGNO 4.14.5 for any set of simple generators. -/
theorem semisimple_adjointSubcategory_support (S : Set (SimpleClass C)) :
    adjointSubcategory (simpleSupport S) = simpleSupport ((B).adjointSupport S) := by
  refine adjointSubcategory_support_of_generators B ss
    (semisimple_coeff_dual_ne_zero_iff k ss) ?_ S ?_
  · intro Q hq R hR i hi
    exact (B).generated_subset (hq.isClosedSupport k ss) (fun {_} h => hR _ h) hi
  · exact simpleSupport.isTensor_of_isClosedSupport k ss
      ⟨fun h => .unit h, fun h => .dual h, fun hi hj hc => .mul hi hj hc⟩

/-- The adjoint subcategory is supported on the adjoint subring. -/
theorem semisimple_adjointSubcategory_top :
    adjointSubcategory (⊤ : ObjectProperty C) = simpleSupport ((B).adjointSupport Set.univ) := by
  have e : simpleSupport (Set.univ : Set (SimpleClass C)) = ⊤ :=
    funext fun X => propext ⟨fun _ => trivial, fun _ _ _ => Set.mem_univ _⟩
  exact e ▸ semisimple_adjointSubcategory_support k ss Set.univ

/-- The categorical part of EGNO 4.14.7. Taking simple labels and taking
the full subcategory supported on them are mutually inverse and order preserving. -/
def gradingSupportOrderIso : TensorSerreOverAdjoint C ≃o (B).ClosedOverAdjoint where
  toFun D := ⟨{i | D.val i.rep}, D.property.1.isClosedSupport k ss, by
    intro i hi
    apply D.property.2.2 i.rep
    rw [semisimple_adjointSubcategory_top k ss]
    exact (simpleSupport.rep_iff _ i).mpr hi⟩
  invFun S :=
    let h := simpleSupport.isTensor_of_isClosedSupport k ss S.property.1
    ⟨simpleSupport S.val, h, h.serre_of_semisimple ss, by
      rw [semisimple_adjointSubcategory_top k ss]
      exact fun X hx i hi => S.property.2 (hx i hi)⟩
  left_inv D := Subtype.ext (funext fun X =>
    propext (D.property.1.iff_support_of_semisimple (ss X)).symm)
  right_inv S := Subtype.ext (Set.ext fun i => simpleSupport.rep_iff S.val i)
  map_rel_iff' := by
    intro D E
    constructor
    · intro h X hx
      apply (E.property.1.iff_support_of_semisimple (ss X)).mpr
      exact fun i hi => h ((D.property.1.iff_support_of_semisimple (ss X)).mp hx i hi)
    · exact fun h i hi => h i.rep hi

@[simp] theorem mem_gradingSupportOrderIso (D : TensorSerreOverAdjoint C) (i : SimpleClass C) :
    i ∈ (gradingSupportOrderIso k ss D).val ↔ D.val i.rep := Iff.rfl

@[simp] theorem gradingSupportOrderIso_symm_val (S : (B).ClosedOverAdjoint) :
    ((gradingSupportOrderIso k ss).symm S).val = simpleSupport S.val := rfl

end CatLib
