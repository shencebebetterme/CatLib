/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:23:08 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralFiber
public import CatLib.TensorCategory.Tannaka.RepresentationGroup
public import CatLib.FusionCategory.Grading.RepresentationTensor

/-! # The tensor automorphism attached to a simple object (EGNO 9.13.1)

Transporting a column across a simple object gives a new column by Schur's
lemma. Naturality and the tensor law in the center make this a tensor
automorphism of the ordinary fiber functor on representations.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralFiber
open CategoryTheory MonoidalCategory Limits FusionCenter Tannaka
open Functor.LaxMonoidal FiniteGroupRepresentations
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {C : Type*} [Category* C] [FusionCategory k C]

local notation "U" => 𝟙_ C
local notation "L" => underlying (𝟭 (FDRep k G))

section
omit [Finite G] [NeZero (Nat.card G : k)]
variable (X : C) [Simple X]

/-- A column with source a simple object has scalar coefficients when
the target is the corresponding sum of copies of that simple. -/
def whiskerEquiv {Y : C} (h : IsSumOfTensorUnits Y) :
    ((U) ⟶ Y) ≃ₗ[k] (X ⊗ (U) ⟶ X ⊗ Y) := by
  let := faithful_tensorLeft_of_nonzero k X (fun z => id_nonzero X (z.eq_of_src _ _))
  refine LinearEquiv.ofBijective ((tensorLeft X).mapLinearMap k)
    ⟨(tensorLeft X).map_injective, ?_⟩
  intro f
  change X ⊗ (U) ⟶ X ⊗ Y at f
  obtain ⟨n, ⟨e⟩⟩ := h
  let B := fun _ : Fin n => (U)
  let p i := e.hom ≫ biproduct.π B i
  let q i := biproduct.ι B i ≫ e.inv
  have total : ∑ i, p i ≫ q i = 𝟙 Y := by
    simp only [p, q, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total]
    erw [Category.comp_id, Iso.hom_inv_id]
  let : Simple (X ⊗ (U)) := Simple.of_iso (ρ_ X)
  choose c hc using fun i => endomorphism_simple_eq_smul_id k (f ≫ X ◁ p i)
  refine ⟨∑ i, c i • q i, ?_⟩
  change X ◁ (∑ i, c i • q i) = f
  have term (i : Fin n) : X ◁ (c i • q i) = f ≫ X ◁ (p i ≫ q i) := by
    rw [MonoidalLinear.whiskerLeft_smul, ← Category.id_comp (X ◁ q i),
      ← Linear.smul_comp, hc, Category.assoc, whiskerLeft_comp X (p i) (q i)]
  rw [whiskerLeft_sum]
  simp_rw [term]
  rw [← Preadditive.comp_sum, ← whiskerLeft_sum, total, whiskerLeft_id, Category.comp_id]

variable {F : FDRep k G ⥤ Center C} [F.Braided] (d : Frame F)
    (sums : ∀ V, IsSumOfTensorUnits (F.obj V).1)

/-- The linear operator on vector labels induced by the crossing with `X`. -/
def cross (V : FDRep k G) : V →ₗ[k] V :=
  (d.col V).symm.toLinearMap ∘ₗ (whiskerEquiv (k := k) X (sums V)).symm.toLinearMap ∘ₗ
    Linear.leftComp k _ ((ρ_ X).hom ≫ (λ_ X).inv) ∘ₗ
    Linear.rightComp k _ ((F.obj V).2.β X).hom ∘ₗ
    (tensorRight X).mapLinearMap k ∘ₗ (d.col V).toLinearMap

include sums in
@[reassoc] theorem column_cross (V : FDRep k G) (v : V) :
    d.col V v ▷ X ≫ ((F.obj V).2.β X).hom =
      (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ d.col V (cross X d sums V v) := by
  change _ = (λ_ X).hom ≫ (ρ_ X).inv ≫
    whiskerEquiv (k := k) X (sums V) (d.col V (cross X d sums V v))
  simp only [cross, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  change _ = (λ_ X).hom ≫ (ρ_ X).inv ≫
    ((ρ_ X).hom ≫ (λ_ X).inv) ≫ d.col V v ▷ X ≫ ((F.obj V).2.β X).hom
  simp

local notation "I" => 𝟙_ (Center C)

include sums in
theorem cross_eq (V : FDRep k G) (v w : V)
    (h : d.col V v ▷ X ≫ ((F.obj V).2.β X).hom =
      ((I).2.β X).hom ≫ X ◁ d.col V w) :
    cross X d sums V v = w := by
  apply (d.col V).injective
  apply (whiskerEquiv (k := k) X (sums V)).injective
  change X ◁ _ = X ◁ _
  apply (cancel_epi ((I).2.β X).hom).mp
  rw [← h, column_cross X d sums]
  change ((λ_ X).hom ≫ (ρ_ X).inv) ≫ _ = _
  rw [Category.assoc]

/-- On each simple object, the crossing is natural in the representation. -/
def operator : (L) ⟶ (L) where
  app V := ModuleCat.ofHom (cross X d sums V)
  naturality {V W} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change cross X d sums W (f.hom v) = f.hom (cross X d sums V v)
    apply cross_eq
    rw [d.natural, d.natural, comp_whiskerRight_assoc, (F.map f).comm, column_cross_assoc X d sums,
      ← whiskerLeft_comp]
    change _ = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ _
    rw [Category.assoc]

include sums in
theorem cross_tensor (V W : FDRep k G) (v : V) (w : W) :
    cross X d sums (V ⊗ W) (v ⊗ₜ[k] w) = cross X d sums V v ⊗ₜ[k] cross X d sums W w := by
  apply cross_eq
  have hc (A : FDRep k G) (a : A) : d.col A a ▷ X ≫ ((F.obj A).2.β X).hom =
      ((I).2.β X).hom ≫ X ◁ d.col A (cross X d sums A a) := by
    change _ = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ _
    rw [Category.assoc, column_cross X d sums]
  have prod := FusionGrading.cross_product (X := I) (Y := I) (Z := F.obj V) (W := F.obj W)
    X (d.col V v) _ (d.col W w) _ (hc V v) (hc W w)
  have ht : (λ_ (U)).inv ▷ X ≫ (((I) ⊗ (I)).2.β X).hom =
      ((I).2.β X).hom ≫ X ◁ (λ_ (U)).inv := by
    have h := ((λ_ (I)).inv).comm X
    rw [Center.leftUnitor_inv_f] at h
    exact h
  rw [d.tensor, d.tensor, comp_whiskerRight_assoc, comp_whiskerRight_assoc, (μ F V W).comm,
    ← Category.assoc ((d.col V v ⊗ₘ d.col W w) ▷ X), prod, Category.assoc,
    ← Category.assoc, ht, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]

instance operator_monoidal : (operator X d sums).IsMonoidal where
  unit := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change cross X d sums (𝟙_ (FDRep k G)) (1 : k) = (1 : k)
    apply cross_eq
    rw [d.unit]
    exact (ε F).comm X
  tensor V W := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    exact cross_tensor X d sums V W

end

variable (X : C) [Simple X] {F : FDRep k G ⥤ Center C} [F.Braided] (d : Frame F)
    (sums : ∀ V, IsSumOfTensorUnits (F.obj V).1)

/-- With the convention `V ⊗ X ⟶ X ⊗ V`, the element acting on
the vector label is the inverse of the degree. -/
def degree : G :=
  ((actionAutEquiv ((CategoryTheory.Equivalence.refl : FDRep k G ≌ FDRep k G))).symm
    (asTensorAut (operator X d sums)))⁻¹

omit [NeZero (Nat.card G : k)] in
include sums in
theorem degree_apply (V : FDRep k G) (v : V) :
    V.ρ (degree X d sums)⁻¹ v = cross X d sums V v := by
  let E := (CategoryTheory.Equivalence.refl : FDRep k G ≌ FDRep k G)
  have eq : actionAutEquiv E (degree X d sums)⁻¹ = asTensorAut (operator X d sums) := by
    rw [degree, inv_inv]
    exact (actionAutEquiv E).apply_symm_apply _
  rw [actionAutEquiv_apply] at eq
  exact ConcreteCategory.congr_hom
    (congrArg (fun a => (TensorAut.plain a).hom.app V) eq) v

end CatLib.CentralFiber
