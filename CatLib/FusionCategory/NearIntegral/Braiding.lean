/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:49:47 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spherical
public import CatLib.FusionCategory.Grading.AdjointCentralizer
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Symmetric.Dominant
public import CatLib.Modular.PositiveTwist
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # Transparency in near-integral fusion categories

The exceptional simple generates the whole category. On a complementary
simple the double braiding with this generator is scalar. Ribbon dimension
on that simple equals FP dimension for every ribbon structure, so its
Drinfeld dimension detects transparency without any positivity hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "L" => SimpleClass C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
local notation "d" => (fun i : L => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))
include h

theorem transparent_iff (X : C) :
    braidedCentralizer (⊤ : ObjectProperty C) X ↔ Centralizes X ρ.rep := by
  have gen := h.generator
  unfold IsTensorGenerator at gen
  rw [← gen, braidedCentralizer_tensorSerreClosure (k := ℂ)]
  exact ⟨fun a => a _ rfl, fun a Y e => e ▸ a⟩

/-- Every pivotal dimension agrees with FP dimension away from ρ. -/
theorem pivotal_dimension (p : PivotalStructure C) {i : L} (hi : i ≠ ρ) :
    pivotalDimension ℂ p i.rep = d i := by
  apply mul_right_cancel₀ (show pivotalDimension ℂ p ρ.rep ≠ 0 from
    simple_quantumDimension_ne_zero ℂ (X := ρ.rep) (p.iso.app ρ.rep))
  rw [← pivotalDimension_tensor, pivotalDimension_sum_simples, sum_eq_single ρ]
  · simp only [h.fusion_natural hi, Complex.ofReal_natCast, fusionMultiplicity]
  · intro l _ hl
    have e : Module.finrank ℂ (l.rep ⟶ i.rep ⊗ ρ.rep) = 0 := h.no_other_constituent hi hl
    rw [e, Nat.cast_zero, zero_mul]
  · simp

/-- An isotypic tensor product carries a scalar twist. -/
theorem tensor_twist (r : RibbonStructure C) {i : L} (hi : i ≠ ρ) :
    r.θ.hom.app (i.rep ⊗ ρ.rep) = twistScalar ℂ r ρ • 𝟙 _ := by
  apply Semisimple.map_ext_simple (𝟭 C) (X := i.rep ⊗ ρ.rep)
    (IsMultifusionCategory.semisimple (k := ℂ) _)
  intro l f
  change l.rep ⟶ i.rep ⊗ ρ.rep at f
  change f ≫ r.θ.hom.app _ = f ≫ (twistScalar ℂ r ρ • 𝟙 (i.rep ⊗ ρ.rep))
  by_cases zero : f = 0
  · simp [zero]
  have eq : l = ρ := by
    by_contra ne
    have e : 0 < Module.finrank ℂ (l.rep ⟶ i.rep ⊗ ρ.rep) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,zero⟩
    exact e.ne' (h.no_other_constituent hi ne)
  subst l
  have nat := r.θ.hom.naturality f
  change f ≫ _ = r.θ.hom.app ρ.rep ≫ f at nat
  rw [nat, ← twistScalar_smul_id ℂ r ρ]
  simp [Linear.smul_comp, Linear.comp_smul]

theorem twist_smul_monodromy (r : RibbonStructure C) {i : L} (hi : i ≠ ρ) :
    twistScalar ℂ r i • (doubleBraiding i.rep ρ.rep).hom = 𝟙 _ := by
  let M := (doubleBraiding i.rep ρ.rep).hom
  have e := h.tensor_twist r hi
  rw [r.tensor, ← twistScalar_smul_id ℂ r i, ← twistScalar_smul_id ℂ r ρ] at e
  have eq : twistScalar ℂ r ρ • (twistScalar ℂ r i • M) = twistScalar ℂ r ρ • 𝟙 _ := by
    simpa [M, MonoidalCategory.tensorHom_def, Linear.comp_smul, smul_smul, mul_comm] using e
  have scalar := (smul_right_injective _ (Vafa.twistUnit ℂ r ρ).ne_zero) eq
  change twistScalar ℂ r i • M = 𝟙 _ at scalar
  exact scalar

theorem transparent_iff_twist (r : RibbonStructure C) {i : L} (hi : i ≠ ρ) :
    (Z).mem i ↔ twistScalar ℂ r i = 1 := by
  change braidedCentralizer ⊤ i.rep ↔ _
  rw [h.transparent_iff]
  let M := (doubleBraiding i.rep ρ.rep).hom
  have scalar := h.twist_smul_monodromy r hi
  change twistScalar ℂ r i • M = 𝟙 _ at scalar
  change M = 𝟙 _ ↔ _
  constructor
  · intro cen
    obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℂ (ρ.rep ⟶ i.rep ⊗ ρ.rep) from by
        have pos := fusionFPDim_rep_pos ℂ i
        rw [h.fusion_natural hi] at pos
        exact_mod_cast pos)
    apply smul_left_injective ℂ nz
    change twistScalar ℂ r i • f = (1 : ℂ) • f
    have v := congrArg (f ≫ ·) scalar
    simpa [cen, Linear.comp_smul] using v
  · intro eq
    simpa [eq] using scalar

theorem transparent_iff_drinfeld {i : L} (hi : i ≠ ρ) :
    (Z).mem i ↔ drinfeldDimension ℂ i.rep = d i := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  let r := ribbonOfSphericalPivot ℂ p hs
  have cl := scalar_twist_closure r i.rep (i.repᘁ : C) (twistScalar_smul_id ℂ r i).symm
  have eq : twistScalar ℂ r i * drinfeldDimension ℂ i.rep = d i := by
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    apply smul_left_injective ℂ (id_nonzero (𝟙_ C))
    change (twistScalar ℂ r i * drinfeldDimension ℂ i.rep) • 𝟙 (𝟙_ C) = d i • 𝟙 (𝟙_ C)
    rw [mul_smul, ← drinfeldDimension_closure ℂ (inferInstance : ExactPairing i.rep (i.repᘁ : C))]
    rw [ribbonTrace_id_eq_pivotalDimension, h.pivotal_dimension _ hi] at cl
    exact cl
  rw [h.transparent_iff_twist r hi]
  exact ⟨fun e => by rwa [e, one_mul] at eq, fun e =>
    mul_right_cancel₀ (simple_quantumDimension_ne_zero ℂ (drinfeldIso i.rep))
      (eq.trans (e.symm.trans (one_mul _).symm))⟩

theorem exceptional_transparent_iff :
    (Z).mem ρ ↔ ∀ X Y : C, Centralizes X Y := by
  refine ⟨fun tr X Y => ?_, fun sym Y _ => sym _ Y⟩
  exact (h.transparent_iff X).mpr (tr X trivial).symm Y trivial

/-- Lemma 4.8. Every fully faithful braided embedding of a Tannakian
category lands in the Müger center. -/
theorem tannakian_le_center {D : Type*} [Category* D] [SymmetricFusionCategory ℂ D]
    (F : D ⥤ C) [F.Additive] [F.Linear ℂ] [F.Braided] (ff : F.FullyFaithful)
    (tan : IsTannakian ℂ D) : FusionImage.classes ℂ F ff ≤ (Z) := by
  intro i mem
  obtain ⟨X,⟨e⟩⟩ := show F.essImage i.rep from mem
  by_cases hi : i = ρ
  · subst i
    let : F.Faithful := ff.faithful
    have cen := (centralizes_map_iff F X X).mpr (centralizes_of_symmetric X X)
    exact (h.transparent_iff _).mpr ((cen.of_mono_right e.inv).symm.of_mono_right e.inv)
  apply (h.transparent_iff_drinfeld hi).mpr
  have pos := isTannakian_iff_positive.mp tan
  have iso : drinfeldDimension ℂ (F.obj X) = drinfeldDimension ℂ i.rep :=
    quantumDimension_conjugate ℂ e _ _ (drinfeldIso_natural e.hom)
  rw [← iso, drinfeldDimension_map, ← symmetricDimension_eq_drinfeldDimension,
    pos.dim_eq X, ← fusionFPDim_map ℂ F (fun U V => (Functor.Monoidal.μIso F U V).symm)
      (Functor.Monoidal.εIso F).symm X, fusionFPDim_iso ℂ e]

omit h in
@[instance_reducible] def inheritedSymmetry (S : ClosedSimpleClasses ℂ C)
    (sym : S ≤ S.centralizer) : SymmetricCategory S.Category where
  symmetry X Y := by
    apply ObjectProperty.hom_ext
    have hx := (ClosedSimpleClasses.property_le_iff _ _).mpr sym X.obj X.property
    rw [ClosedSimpleClasses.centralizer, centralizerClasses_property] at hx
    exact hx Y.obj Y.property

theorem tannakian_of_central (S : ClosedSimpleClasses ℂ C) (sym : S ≤ S.centralizer)
    (central : S ≤ (Z)) (omitρ : ¬ S.mem ρ) :
    letI := S.fusionCategory
    letI := inheritedSymmetry S sym
    IsTannakian ℂ S.Category := by
  let := S.fusionCategory
  let := inheritedSymmetry S sym
  apply IsPositiveSymmetric.isTannakian
  intro j
  let i := (S.simpleEquiv j).val
  have mem : S.mem i := (S.simpleEquiv j).property
  have ne : i ≠ ρ := fun e => omitρ (e ▸ mem)
  let e := S.underlyingRepIso j
  have iso : drinfeldDimension ℂ i.rep = drinfeldDimension ℂ j.rep.obj :=
    quantumDimension_conjugate ℂ e _ _ (drinfeldIso_natural e.hom)
  rw [symmetricDimension_eq_drinfeldDimension, ← drinfeldDimension_map ℂ S.property.ι j.rep,
    S.fpDim_obj]
  change drinfeldDimension ℂ j.rep.obj = _
  rw [← iso, ← fusionFPDim_iso ℂ e]
  exact (h.transparent_iff_drinfeld ne).mp (central mem)

/-- Proposition 4.9. For a nonsymmetric braiding the Müger center is
Tannakian. Together with Lemma 4.8 this gives the greatest such subcategory. -/
theorem center_tannakian (ns : ¬ ∀ X Y : C, Centralizes X Y) :
    letI := (Z).fusionCategory
    IsTannakian ℂ (Z).Category := by
  exact h.tannakian_of_central (Z) (fun _ hi Y _ => hi Y trivial) le_rfl (fun e => ns (h.exceptional_transparent_iff.mp e))

end CatLib.IsNearIntegralAt
