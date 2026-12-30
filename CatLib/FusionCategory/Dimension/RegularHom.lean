/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:35:22 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # FP-weighted Hom multiplicities along tensor functors

For an additive functor from a split fusion category, sum the dimensions
of maps from its simple images with their FP weights. Moving a dualizable
tensor factor across Hom makes this sum an eigenfunction for tensoring
by objects in the image. The target can be an additive monoidal category.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {B : Type*} [Category* B] [Preadditive B] [Linear k B]
    (F : C ⥤ B) [F.Additive]
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- FP dimension expanded in simple multiplicities. -/
theorem fusionFPDim_sum_simples (X : C) : fusionFPDim k X =
    ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep := by
  rw [← fusionFPCharacter_of]
  conv_lhs => rw [GrothendieckRing.of_eq_sum_simples k X]
  simp [zsmul_eq_mul]

/-- Maps out of the image of a finite biproduct are determined linearly by
their components, even when the target only has the mapped biproduct. -/
def homFromImageBiproduct {I : Type*} [Fintype I] (v : I → C) (Y : B) :
    (F.obj (⨁ v) ⟶ Y) ≃ₗ[k] ((j : I) → F.obj (v j) ⟶ Y) where
  toFun f j := F.map (biproduct.ι v j) ≫ f
  invFun a := ∑ j, F.map (biproduct.π v j) ≫ a j
  left_inv f := by
    simp_rw [← Category.assoc, ← F.map_comp]
    rw [← Preadditive.sum_comp, ← F.map_sum, biproduct.total, F.map_id, Category.id_comp]
  right_inv a := by
    funext j
    change F.map (biproduct.ι v j) ≫ (∑ l, F.map (biproduct.π v l) ≫ a l) = a j
    rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · simp [← F.map_comp_assoc]
    · intro l _ hj
      simp [← F.map_comp_assoc, Ne.symm hj]
    · simp
  map_add' f g := by funext j; simp
  map_smul' r f := by funext j; simp

variable [hfinite : ∀ A B' : B, Module.Finite k (A ⟶ B')]

/-- Contravariant image Hom multiplicities are additive over simple decompositions. -/
theorem finrank_hom_from_image (X : C) (Y : B) :
    Module.finrank k (F.obj X ⟶ Y) = ∑ i : SimpleClass C,
      Module.finrank k (i.rep ⟶ X) * Module.finrank k (F.obj i.rep ⟶ Y) := by
  obtain ⟨n,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k X
  let W := fun j => (v j).rep
  have h := ((Linear.homCongr k (F.mapIso e) (Iso.refl Y)).trans (homFromImageBiproduct k F W Y)).finrank_eq
  rw [h, Module.finrank_pi_fintype]
  have count (i : SimpleClass C) : Module.finrank k (i.rep ⟶ X) = ∑ j, if i = v j then 1 else 0 := by
    refine (hom_finrank_map_of_decomposition k e (𝟭 C) i.rep).trans ?_
    simp only [Functor.id_obj, simpleClass_hom_finrank]
  simp_rw [count, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [W, ite_mul]

/-- Sum of Hom multiplicities from the simple images, weighted by their FP dimensions. -/
def regularHomWeight (Y : B) : ℝ := ∑ i : SimpleClass C,
  fusionFPDim k i.rep * (Module.finrank k (F.obj i.rep ⟶ Y) : ℝ)

/-- Weight the contribution of each source simple by an additional scalar.
Characteristic functions select a homogeneous component. -/
def weightedRegularHom (w : SimpleClass C → ℝ) (Y : B) : ℝ := ∑ i : SimpleClass C,
  w i * (fusionFPDim k i.rep * (Module.finrank k (F.obj i.rep ⟶ Y) : ℝ))

omit [IsAlgClosed k] [F.Additive] hfinite in
theorem weightedRegularHom_iso (w : SimpleClass C → ℝ) {X Y : B} (e : X ≅ Y) :
    weightedRegularHom k F w X = weightedRegularHom k F w Y := by
  unfold weightedRegularHom
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a : ℕ => w i * (fusionFPDim k i.rep * a))
    (Linear.homCongr k (Iso.refl _) e).finrank_eq

omit [IsAlgClosed k] [F.Additive] hfinite in
@[simp] theorem weightedRegularHom_one (X : B) :
    weightedRegularHom k F (fun _ => 1) X = regularHomWeight k F X := by
  simp [weightedRegularHom,regularHomWeight]

omit [IsAlgClosed k] [F.Additive] hfinite in
theorem regularHomWeight_iso {X Y : B} (e : X ≅ Y) : regularHomWeight k F X = regularHomWeight k F Y := by
  simpa only [weightedRegularHom_one] using weightedRegularHom_iso k F (fun _ => 1) e

variable [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [F.Monoidal]

/-- Weights transport across a tensor factor when they agree along
the edges of its left fusion matrix. -/
theorem weightedRegularHom_tensor (A : C) [ExactPairing (F.obj A) (F.obj (Aᘁ : C))]
    (s t : SimpleClass C → ℝ)
    (edge : ∀ i j : SimpleClass C, (∃ f : i.rep ⟶ A ⊗ j.rep, f ≠ 0) → s i = t j)
    (Y : B) :
    weightedRegularHom k F s (F.obj A ⊗ Y) = fusionFPDim k A * weightedRegularHom k F t Y := by
  have h (w : SimpleClass C) : Module.finrank k (F.obj w.rep ⟶ F.obj A ⊗ Y) =
      Module.finrank k (F.obj ((Aᘁ : C) ⊗ w.rep) ⟶ Y) :=
    ((tensorLeftHomLinearEquiv k _ (F.obj A) (F.obj (Aᘁ : C)) _).symm.trans
      (Linear.homCongr k (Functor.Monoidal.μIso F _ _) (Iso.refl _))).finrank_eq
  have dual (w j : SimpleClass C) : Module.finrank k (j.rep ⟶ (Aᘁ : C) ⊗ w.rep) =
      Module.finrank k (w.rep ⟶ A ⊗ j.rep) :=
    (simple_hom_finrank_swap k j.rep _).trans (tensorLeftHomLinearEquiv k w.rep A (Aᘁ : C) j.rep).finrank_eq
  unfold weightedRegularHom
  have coeff (w : SimpleClass C) := (h w).trans (finrank_hom_from_image k F ((Aᘁ : C) ⊗ w.rep) Y)
  simp_rw [coeff, Nat.cast_sum, Finset.mul_sum, Nat.cast_mul, dual]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have weight (i : SimpleClass C) :
      s i * (fusionFPDim k i.rep * ((Module.finrank k (i.rep ⟶ A ⊗ j.rep) : ℝ) *
        Module.finrank k (F.obj j.rep ⟶ Y))) =
      t j * ((Module.finrank k (i.rep ⟶ A ⊗ j.rep) : ℝ) * fusionFPDim k i.rep) *
        Module.finrank k (F.obj j.rep ⟶ Y) := by
    by_cases z : Module.finrank k (i.rep ⟶ A ⊗ j.rep) = 0
    · simp [z]
    rw [edge i j (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero z))]
    ring
  simp_rw [weight,← Finset.sum_mul,← Finset.mul_sum]
  rw [← fusionFPDim_sum_simples, fusionFPDim_tensor]
  ring

/-- Tensoring by an image object scales the regular Hom weight by its FP dimension. -/
theorem regularHomWeight_tensor (A : C) [ExactPairing (F.obj A) (F.obj (Aᘁ : C))] (Y : B) :
    regularHomWeight k F (F.obj A ⊗ Y) = fusionFPDim k A * regularHomWeight k F Y := by
  simpa only [weightedRegularHom_one] using
    weightedRegularHom_tensor k F A (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl) Y

end CatLib
