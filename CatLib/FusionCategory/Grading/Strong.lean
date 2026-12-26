/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:05:54 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.FusionCategory.GradedComponents
public import CatLib.TensorCategory.Growth
public import CatLib.TensorCategory.Module.HopfBimoduleObject

/-! # Strong gradings of fusion categories

Galindo, *Clifford theory for tensor categories*, Lemma 3.1. The product
subcategory allows sums of products, without closing under retracts.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
open FiniteTensorCategory GrothendieckRing
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Every object of degree `gh` is a finite sum of products in degrees `g,h`. -/
def IsStrong : Prop :=
  ∀ g h : G, ∀ Z : C, γ.component k C (g*h) Z →
    ∃ (n : ℕ) (X : Fin n → γ.Component g) (Y : Fin n → γ.Component h),
      Nonempty (Z ≅ ⨁ fun i => (X i).obj ⊗ (Y i).obj)

/-- A one-sided tensor inverse suffices in a finite tensor category. -/
theorem _root_.CatLib.FiniteTensorCategory.invertible_of_rightInverse
    (k : Type*) [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FiniteTensorCategory k D]
    {X Y : D} (e : X ⊗ Y ≅ 𝟙_ D) : IsTensorInvertible X := by
  have d := fpDim_iso k e
  rw [fpDim_tensor, fpDim_unit] at d
  have hx := one_le_fpDim_of_nonzero k (X := X) (fun z => by
    rw [(fpDim_eq_zero_iff k X).mpr z, zero_mul] at d
    exact zero_ne_one d)
  have hy := one_le_fpDim_of_nonzero k (X := Y) (fun z => by
    rw [(fpDim_eq_zero_iff k Y).mpr z, mul_zero] at d
    exact zero_ne_one d)
  apply invertible_of_fpDim_one k
  exact le_antisymm ((le_mul_of_one_le_right (zero_le_one.trans hx) hy).trans_eq d) hx

variable {γ} in
theorem IsStrong.invertible (s : γ.IsStrong) (g : G) :
    ∃ X : C, γ.component k C g X ∧ IsTensorInvertible X := by
  let := FusionCategory.simpleUnit (C := C) k
  obtain ⟨n, X, Y, ⟨e⟩⟩ := s g g⁻¹ (𝟙_ C) (by
    rw [mul_inv_cancel]
    exact (γ.component k C 1).prop_unit)
  let V (i : Fin n) := (X i).obj ⊗ (Y i).obj
  obtain ⟨i, hi⟩ : ∃ i, biproduct.ι V i ≫ e.inv ≠ 0 := by
    by_contra! h
    apply id_nonzero (𝟙_ C)
    have z : e.inv = 0 := biproduct.hom_ext' _ _ (fun i => by rw [comp_zero]; exact h i)
    rw [← e.hom_inv_id, z, comp_zero]
  let := (Simple.mono_isIso_iff_nonzero _).mpr hi
  exact ⟨_, (X i).property, invertible_of_rightInverse k (asIso (biproduct.ι V i ≫ e.inv))⟩

/-- With an invertible of degree `g` a single product already suffices. -/
theorem factor_of_invertible {g h : G} {X Z : C} (hx : γ.component k C g X)
    (inv : IsTensorInvertible X) (hz : γ.component k C (g*h) Z) :
    ∃ Y : γ.Component h, Nonempty (Z ≅ X ⊗ Y.obj) := by
  let := (inv.pairing_isIso (Xᘁ : C)).2
  refine ⟨⟨Xᘁ ⊗ Z, by simpa using γ.tensor_support (γ.rightDual_support hx) hz⟩,
    ⟨(λ_ Z).symm ≪≫ (asIso (η_ X (Xᘁ : C)) ⊗ᵢ Iso.refl Z) ≪≫ α_ _ _ _⟩⟩

theorem strong_iff : γ.IsStrong ↔ ∀ g : G, ∃ X : C, γ.component k C g X ∧ IsTensorInvertible X := by
  refine ⟨fun s => s.invertible, fun s g h Z hz => ?_⟩
  obtain ⟨X, hx, inv⟩ := s g
  obtain ⟨Y, ⟨e⟩⟩ := γ.factor_of_invertible hx inv hz
  exact ⟨1, fun _ => ⟨X, hx⟩, fun _ => Y, ⟨e ≪≫ (biproductUniqueIso (fun _ : Fin 1 => X ⊗ Y.obj)).symm⟩⟩

variable {γ} in
theorem IsStrong.faithful (s : γ.IsStrong) : γ.IsFaithful := by
  intro g
  obtain ⟨X, hx, inv⟩ := s.invertible g
  let := FusionCategory.simpleUnit (C := C) k
  let := inv.simple
  exact ⟨SimpleClass.of X, hx _ ⟨(SimpleClass.repOfIso X).hom,
    (isIso_iff_nonzero _).mp inferInstance⟩⟩

end CatLib.FusionGrading
