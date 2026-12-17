/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:18:10 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Separability
public import CatLib.TensorCategory.QuantumTraceLaws
public import CatLib.TensorCategory.Pivotal.Trace

/-! # Condensation of an order-two boson

For a simple object `J` with `J ⊗ J ≅ 𝟙` and trivial self-braiding, the
direct sum `𝟙 ⊞ J` has a commutative algebra structure. The hexagon supplies
the associativity relation on three copies of `J`.
-/

@[expose] public section
noncomputable section
namespace CatLib.BosonAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
attribute [local instance] Abelian.hasFiniteBiproducts
variable {J : C} (e : J ⊗ J ≅ 𝟙_ C)

local notation "U" => 𝟙_ C
local notation "A" => (U) ⊞ J
local notation "i" => (biprod.inl : (U) ⟶ (A))
local notation "j" => (biprod.inr : J ⟶ (A))
local notation "r" => (biprod.fst : (A) ⟶ (U))
local notation "s" => (biprod.snd : (A) ⟶ J)

private theorem ext_map (F : C ⥤ C) [F.Additive] {Y : C} {f g : F.obj (A) ⟶ Y}
    (h₀ : F.map i ≫ f = F.map i ≫ g) (h₁ : F.map j ≫ f = F.map j ≫ g) : f = g := by
  have h := congrArg F.map (show r ≫ i + s ≫ j = 𝟙 (A) from biprod.total)
  rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at h
  rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₀, h₁]

private theorem ext_two (F : C ⥤ C) [F.Additive] {Y : C} {f g : F.obj ((A) ⊗ (A)) ⟶ Y}
    (h₀₀ : F.map (i ⊗ₘ i) ≫ f = F.map (i ⊗ₘ i) ≫ g)
    (h₀₁ : F.map (i ⊗ₘ j) ≫ f = F.map (i ⊗ₘ j) ≫ g)
    (h₁₀ : F.map (j ⊗ₘ i) ≫ f = F.map (j ⊗ₘ i) ≫ g)
    (h₁₁ : F.map (j ⊗ₘ j) ≫ f = F.map (j ⊗ₘ j) ≫ g) : f = g := by
  apply ext_map (tensorRight (A) ⋙ F)
  · apply ext_map (tensorLeft (U) ⋙ F)
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₀₀
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₀₁
  · apply ext_map (tensorLeft J ⋙ F)
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₁₀
    · simpa only [tensorHom_def', F.map_comp, Category.assoc] using! h₁₁

/-- Multiplication is determined by the unitors and the chosen square of `J`. -/
def product : (A) ⊗ (A) ⟶ (A) :=
  ((r ⊗ₘ r) ≫ (λ_ (U)).hom ≫ i) + ((r ⊗ₘ s) ≫ (λ_ J).hom ≫ j) +
  ((s ⊗ₘ r) ≫ (ρ_ J).hom ≫ j) + ((s ⊗ₘ s) ≫ e.hom ≫ i)

theorem product_00 : (i ⊗ₘ i) ≫ product e = (λ_ (U)).hom ≫ i := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

theorem product_01 : (i ⊗ₘ j) ≫ product e = (λ_ J).hom ≫ j := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

theorem product_10 : (j ⊗ₘ i) ≫ product e = (ρ_ J).hom ≫ j := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

theorem product_11 : (j ⊗ₘ j) ≫ product e = e.hom ≫ i := by
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def]

private theorem left_map (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (tensorLeft X).map f = X ◁ f := rfl

private theorem right_map (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (tensorRight X).map f = f ▷ X := rfl

theorem one_product : i ▷ (A) ≫ product e = (λ_ (A)).hom := by
  apply ext_map (tensorLeft (U))
  · simpa only [left_map, tensorHom_def', Category.assoc, leftUnitor_naturality] using! product_00 e
  · simpa only [left_map, tensorHom_def', Category.assoc, leftUnitor_naturality] using! product_01 e

theorem product_one : (A) ◁ i ≫ product e = (ρ_ (A)).hom := by
  apply ext_map (tensorRight (U))
  · simpa only [right_map, MonoidalCategory.tensorHom_def, Category.assoc, rightUnitor_naturality, unitors_equal] using! product_00 e
  · simpa only [right_map, MonoidalCategory.tensorHom_def, Category.assoc, rightUnitor_naturality] using! product_10 e

variable [BraidedCategory C] (boson : (β_ J J).hom = 𝟙 _)
include boson

theorem triple :
    e.hom ▷ J ≫ (λ_ J).hom = (α_ J J J).hom ≫ J ◁ e.hom ≫ (ρ_ J).hom := by
  have h := braiding_naturality_left e.hom J =≫ (ρ_ J).hom
  simpa [braiding_tensorUnit_left, braiding_tensor_left_hom, boson] using h

theorem product_assoc :
    product e ▷ (A) ≫ product e = (α_ (A) (A) (A)).hom ≫ (A) ◁ product e ≫ product e := by
  apply ext_map (tensorLeft ((A) ⊗ (A)))
  all_goals apply ext_two (tensorRight _)
  all_goals
    simp only [right_map, left_map, ← MonoidalCategory.tensorHom_def_assoc]
    rw [tensorHom_comp_whiskerRight_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc]
    simp only [product_00, product_01, product_10, product_11,
      ← whiskerRight_comp_tensorHom_assoc, ← whiskerLeft_comp_tensorHom_assoc]
  all_goals first | simpa only [Category.assoc] using (triple e boson =≫ j) | monoidal

theorem product_comm : (β_ (A) (A)).hom ≫ product e = product e := by
  apply ext_two (𝟭 C)
  all_goals
    simp only [CategoryTheory.Functor.id_map, braiding_naturality_assoc, product_00, product_01,
      product_10, product_11, boson, braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp [← unitors_equal]

/-- The group algebra of the order-two boson in the ambient braided category. -/
@[instance_reducible] def algebra (boson : (β_ J J).hom = 𝟙 _) : MonObj (A) where
  one := i
  mul := product e
  one_mul := one_product e
  mul_one := product_one e
  mul_assoc := product_assoc e boson

/-- Using the square as a cap and its inverse as a cup gives a self-duality. -/
@[instance_reducible] def selfPairing (boson : (β_ J J).hom = 𝟙 _) : ExactPairing J J where
  evaluation' := e.hom
  coevaluation' := e.inv
  evaluation_coevaluation' := by
    apply (cancel_mono (ρ_ J).hom).mp
    rw [Category.assoc, Category.assoc, ← triple e boson]
    simp
  coevaluation_evaluation' := by
    apply (cancel_mono (λ_ J).hom).mp
    rw [Category.assoc, Category.assoc, triple e boson]
    simp

open FusionCenter FrobeniusPairing
include e

/-- The trace of the Drinfeld map is one for an order-two boson. -/
theorem drinfeld_trace : leftQuantumTrace (drinfeldIso J).hom = 1 := by
  let p := selfPairing e boson
  let q := (inferInstance : ExactPairing J (Jᘁ))
  apply End.ext
  change η_ J (Jᘁ) ≫ (drinfeldIso J).hom ▷ _ ≫ ε_ _ _ = 𝟙 _
  rw [drinfeldIso_evaluation]
  change q.coevaluation' ≫ (β_ J (Jᘁ)).hom ≫ q.evaluation' = _
  rw [← rightDualIso_coevaluation p q, Category.assoc, braiding_naturality_right_assoc,
    rightDualIso_evaluation, boson, Category.id_comp]
  exact e.inv_hom_id

attribute [local instance 2000] RightRigidCategory.rightDual in
theorem nonzero_trace : (leftQuantumTrace (drinfeldIso (A)).hom).asHom ≠ 0 := by
  have h := leftQuantumTrace_biprod (X := (U)) (Y := J) (drinfeldIso (U)).hom (drinfeldIso J).hom
  have hu : (β_ (U) (U)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  rw [← drinfeldIso_natural, ← drinfeldIso_natural, ← Category.assoc, ← Category.assoc s,
    ← Preadditive.add_comp, biprod.total, Category.id_comp, drinfeld_trace e boson,
    drinfeld_trace (λ_ (U)) hu] at h
  intro z
  rw [show leftQuantumTrace (drinfeldIso (A)).hom = 0 from End.ext z] at h
  have hc := congrArg (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm h
  rw [map_zero, map_add, map_one] at hc
  norm_num at hc

omit e boson [BraidedCategory C] in
theorem connected [Simple J] (hne : ¬ Nonempty (J ≅ (U))) :
    Module.finrank ℂ ((U) ⟶ (A)) = 1 := by
  let : Simple (U) := FusionCategory.simpleUnit ℂ
  have nz : i ≠ 0 := by
    intro z
    exact id_nonzero (U) (by rw [← show i ≫ r = 𝟙 (U) from biprod.inl_fst, z, zero_comp])
  apply (finrank_eq_one_iff_of_nonzero' i nz).mpr
  intro f
  have z : f ≫ s = 0 := by
    by_contra h
    let := isIso_of_hom_simple h
    exact hne ⟨(asIso (f ≫ s)).symm⟩
  obtain ⟨a,ha⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ r)
  refine ⟨a, ?_⟩
  apply biprod.hom_ext
  · simpa [Linear.smul_comp] using ha
  · simp [Linear.smul_comp, z]

omit boson [BraidedCategory C] in
private theorem test_unit {X : C} (f : X ⟶ (A)) :
    (f ⊗ₘ i) ≫ product e ≫ r = (ρ_ X).hom ≫ f ≫ r := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc _ (product e), product_one,
    rightUnitor_naturality_assoc]

omit boson [BraidedCategory C] in
private theorem test_boson {X : C} (f : X ⟶ (A)) :
    (f ⊗ₘ j) ≫ product e ≫ r = (f ≫ s) ▷ J ≫ e.hom := by
  rw [← Category.assoc]
  simp only [product, Preadditive.comp_add, tensorHom_comp_tensorHom_assoc]
  simp [MonoidalCategory.tensorHom_def, Preadditive.add_comp]

/-- Pairing against the two summands detects both projections. -/
private theorem perfect :
    letI := algebra e boson
    IsIso (toDual r) := by
  let := algebra e boson
  let : IsCommMonObj (A) := ⟨product_comm e boson⟩
  let : Mono (toDual r) := by
    constructor
    intro X f g h
    have ht {Y : C} (v : Y ⟶ (A)) :
        (f ⊗ₘ v) ≫ product e ≫ r = (g ⊗ₘ v) ≫ product e ≫ r := by
      change (f ⊗ₘ v) ≫ μ[(A)] ≫ r = (g ⊗ₘ v) ≫ μ[(A)] ≫ r
      rw [← toDual_evaluation, tensorHom_comp_whiskerRight_assoc, h,
        tensorHom_comp_whiskerRight_assoc]
    apply biprod.hom_ext
    · have k := ht i
      rw [test_unit, test_unit] at k
      exact (cancel_epi _).mp k
    · have k := ht j
      rw [test_boson, test_boson] at k
      have l := (cancel_mono e.hom).mp k
      have m := congrArg (fun a => a ▷ J) l
      have u : (f ≫ s) ▷ (J ⊗ J) = (g ≫ s) ▷ (J ⊗ J) := by
        apply (cancel_epi (α_ X J J).hom).mp
        rw [← associator_naturality_left, ← associator_naturality_left, m]
      apply (cancel_epi (X ◁ e.hom ≫ (ρ_ X).hom)).mp
      rw [Category.assoc, Category.assoc, ← rightUnitor_naturality, ← rightUnitor_naturality,
        whisker_exchange_assoc, whisker_exchange_assoc, u]
  let d := toDual r
  let S := ShortComplex.cokernelSequence d
  have hs := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact d)
    (inferInstanceAs (Mono d)) (inferInstanceAs (Epi (cokernel.π d)))
  let : Epi (rightAdjointMate d) := (rightDual_shortExact ℂ S hs).epi_g
  let : Epi (toDual r) := by
    rw [← drinfeld_mate r]
    exact epi_comp _ (rightAdjointMate d)
  exact isIso_of_mono_of_epi (toDual r)

/-- The regular algebra of a nontrivial order-two boson is connected étale. -/
theorem connectedEtale [Simple J] (hne : ¬ Nonempty (J ≅ (U))) :
    letI := algebra e boson
    IsConnectedEtaleAlgebraObject ℂ (A) := by
  let := algebra e boson
  let comm : IsCommMonObj (A) := ⟨product_comm e boson⟩
  let : IsIso (toDual r) := perfect e boson
  have hc := connected hne
  exact ⟨⟨comm, separable_of_connected_pairing ℂ _ hc r (nonzero_trace e boson)⟩, hc⟩

end CatLib.BosonAlgebra
