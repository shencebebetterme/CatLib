/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ModuleCategory

/-! # Frobenius–Perron dimensions of the odd coefficients in §9.3

For each simple label `K`, suppose `J ↦ (J ⊠ K*, σ)` is an additive row
of the odd component, intertwining the action of the first neutral factor.
Perron uniqueness determines a scalar per row. Duality exchanges the labels,
so all rows have the same scalar after dividing by the second module dimension.
The equal dimensions of homogeneous components determine that scalar.

This proves the FP formula in (9.4) from structural data. The direct
construction of both identities is in `ParityCorner`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter Limits
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k]
    {B : Type*} [Category* B] [FusionCategory k B] [Fintype (SimpleClass B)]
    {γ : FusionGrading k B ℤˣ}

/-- The additive rows of the odd coefficient product, with the action of
the first neutral factor and the right-dual symmetry of odd labels. -/
structure OddProduct (C M : Type*) [Category* C] [Category* M]
    [FusionCategory k C] [Abelian M] [MonoidalLeftAction C M]
    (γ : FusionGrading k B ℤˣ) where
  base : C ⥤ B
  [baseAdditive : base.Additive]
  tensor (X Y : C) : base.obj (X ⊗ Y) ≅ base.obj X ⊗ base.obj Y
  unit : base.obj (𝟙_ C) ≅ 𝟙_ B
  row : SimpleClass M → M ⥤ B
  [rowAdditive (j : SimpleClass M) : (row j).Additive]
  act (X : C) (J : M) (j : SimpleClass M) :
    (row j).obj (X ⊙ₗ J) ≅ base.obj X ⊗ (row j).obj J
  labels : SimpleClass M × SimpleClass M ≃ {b : SimpleClass B // γ.degree b = -1}
  realize (i j : SimpleClass M) : (row j).obj i.rep ≅ (labels (i, j)).val.rep
  swap (i j : SimpleClass M) :
    ((labels (i, j)).val.repᘁ : B) ≅ (labels (j, i)).val.rep

attribute [instance] OddProduct.baseAdditive OddProduct.rowAdditive

namespace OddProduct

variable {C M : Type*} [Category* C] [Category* M]
    [FusionCategory k C] [Abelian M] [MonoidalLeftAction C M] (P : OddProduct C M γ)

/-- Pull back the FP dimension of the ambient category along an odd row. -/
theorem row_dimension (j : SimpleClass M) :
    IsModuleFPDimension (C := C) k (fun J => fusionFPDim k ((P.row j).obj J)) where
  simple_pos i := by
    rw [fusionFPDim_iso k (P.realize i j)]
    exact fusionFPDim_rep_pos k _
  sum e := fusionFPDim_of_decomposition k ((P.row j).mapIso e ≪≫ (P.row j).mapBiproduct _)
  action X J := by
    rw [fusionFPDim_iso k (P.act X J j), fusionFPDim_tensor,
      fusionFPDim_map k P.base P.tensor P.unit]

/-- Duality exchanges rows and columns without changing FP dimensions. -/
theorem row_symm (i j : SimpleClass M) :
    fusionFPDim k ((P.row j).obj i.rep) = fusionFPDim k ((P.row i).obj j.rep) := by
  rw [fusionFPDim_iso k (P.realize i j), fusionFPDim_iso k (P.realize j i),
    ← fusionFPDim_iso k (P.swap i j), fusionFPDim_dual_rep]

variable [Nonempty (SimpleClass M)]

include P in
theorem faithful : γ.IsFaithful := by
  let a := Classical.arbitrary (SimpleClass M)
  intro g
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact ⟨fusionUnitClass k, γ.degree_unit⟩
  · exact ⟨_, (P.labels (a, a)).property⟩

variable [Fintype (SimpleClass M)]

private theorem component_sum {G : Type*} [Group G] (δ : FusionGrading k B G) (g : G)
    {ι : Type*} [Fintype ι] (e : ι ≃ {i // δ.degree i = g}) :
    (fusionBasedRingData (C := B) k).componentFPDim δ g =
      ∑ i, fusionFPDim k (e i).val.rep ^ 2 := by
  rw [BasedRingData.componentFPDim, ← Finset.sum_filter,
    Finset.sum_subtype (p := fun i => δ.degree i = g) _ (fun i => by simp)]
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
  rfl

/-- Label the odd component by pairs of module simples, then compare its
dimension with the neutral component by faithful grading. -/
theorem sum_sq :
    (∑ ij : SimpleClass M × SimpleClass M, fusionFPDim k ((P.row ij.2).obj ij.1.rep) ^ 2) =
      γ.neutralClasses.fpDim := by
  rw [γ.fpDim_neutralClasses, ← (fusionBasedRingData (C := B) k).componentFPDim_eq_neutral
    γ (fusionBasedRingData_isFusion k).2 P.faithful (-1), component_sum γ _ P.labels]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  dsimp only
  rw [fusionFPDim_iso k (P.realize i j)]

variable {d : M → ℝ} (hd : IsModuleFPDimension (C := C) k d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
include hd irr ss

/-- Perron uniqueness and dual symmetry determine the entire matrix up to
a single positive scalar. -/
theorem proportional_product :
    ∃ r : ℝ, 0 < r ∧ ∀ (J : M) (j : SimpleClass M),
      fusionFPDim k ((P.row j).obj J) = r * (d J * d j.rep) := by
  choose c hc h using fun j => hd.proportional (P.row_dimension j) irr ss
  let a := Classical.arbitrary (SimpleClass M)
  refine ⟨c a / d a.rep, div_pos (hc a) (hd.simple_pos a), fun J j => ?_⟩
  have rel := P.row_symm a j
  rw [h, h] at rel
  have he : c j = c a / d a.rep * d j.rep := by
    rw [div_mul_eq_mul_div, eq_div_iff (hd.simple_pos a).ne']
    exact rel
  rw [h, he, mul_assoc, mul_comm (d j.rep)]

/-- If the neutral category has the dimension of the expected Deligne product,
the normalization of the module dimension vector forces the scalar to be one. -/
theorem fpDim (hN : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) k)
    (h₀ : γ.neutralClasses.fpDim = fusionGlobalFPDim (C := C) k ^ 2)
    (J : M) (j : SimpleClass M) :
    fusionFPDim k ((P.row j).obj J) = d J * d j.rep := by
  obtain ⟨r, hr, eq⟩ := P.proportional_product hd irr ss
  have hp : 0 < fusionGlobalFPDim (C := C) k := by
    rw [← hN]
    exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hd.simple_pos i)) Finset.univ_nonempty
  have mass : (∑ ij : SimpleClass M × SimpleClass M, (d ij.1.rep * d ij.2.rep) ^ 2) =
      fusionGlobalFPDim (C := C) k ^ 2 := by
    rw [Fintype.sum_prod_type, ← hN, pow_two (∑ i : SimpleClass M, d i.rep ^ 2), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  have he := P.sum_sq.trans h₀
  simp only [eq, mul_pow r, ← Finset.mul_sum, mass] at he
  have hr' : r ^ 2 = 1 := mul_right_cancel₀ (sq_pos_of_pos hp).ne' (he.trans (one_mul _).symm)
  have hor : r = 1 := by nlinarith
  rw [eq, hor, one_mul]

/-- Diagonal coefficients are odd simples of the expected FP dimension. -/
theorem diagonal (hN : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) k)
    (h₀ : γ.neutralClasses.fpDim = fusionGlobalFPDim (C := C) k ^ 2)
    (J : M) [Simple J] :
    ∃ _ : Simple ((P.row (SimpleClass.of J)).obj J),
      γ.degree (SimpleClass.of ((P.row (SimpleClass.of J)).obj J)) = -1 ∧
      fusionFPDim k ((P.row (SimpleClass.of J)).obj J) = d J ^ 2 := by
  let i := SimpleClass.of J
  let a : (P.row i).obj J ≅ (P.labels (i,i)).val.rep :=
    (P.row i).mapIso (SimpleClass.repOfIso J).symm ≪≫ P.realize i i
  let : Simple ((P.row i).obj J) := Simple.of_iso a
  refine ⟨this, ?_, ?_⟩
  · have h : SimpleClass.of ((P.row i).obj J) = (P.labels (i,i)).val :=
      (SimpleClass.of_eq_iff.mpr ⟨a⟩).trans (SimpleClass.of_rep _)
    exact (congrArg γ.degree h).trans (P.labels (i,i)).property
  · obtain ⟨n, F, _, ⟨e⟩⟩ := ss J
    have h : d (SimpleClass.of J).rep = d J :=
      (hd.sum (SimpleClass.repOfIso J ≪≫ e)).trans (hd.sum e).symm
    rw [P.fpDim hd irr ss hN h₀, h, pow_two]

end OddProduct

namespace ModuleLink

open DeligneTensorProduct
attribute [local instance] fusionProductCategory
universe w

variable {C D B : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} B]
  [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ B] [Fintype (SimpleClass B)]
  {M A : Type*} [Category* M] [Category* A] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
  [MultifusionCategory ℂ A] {U V : A} [Simple U] [Simple V]
  {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
  [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
  (L : ModuleLink C M u v)
  {γ : FusionGrading ℂ B ℤˣ} (P : OddProduct C M γ)
  (morita : AreCategoricallyMoritaEquivalent.{w,0} ℂ C D)
  (e : γ.Component 1 ≌ FusionProduct ℂ C D) [e.functor.Monoidal] [e.functor.Linear ℂ]
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
  (ss : ∀ Y : M, IsFiniteSemisimple Y)
  (norm : ∀ (J : M) [Simple J], ∃ b : (P.row (SimpleClass.of J)).obj J ≅
    (doubleDual B).obj ((P.row (SimpleClass.of J)).obj J),
    squaredNormOfIso ℂ b = L.squaredNorm J ^ 2)
include morita e irr ss norm

/-- Only the intrinsic squared norm formula remains as a numerical assumption
on the odd product. The FP equality follows from the action and duality. -/
theorem hasGradedCorner_of_oddProduct (d : M → ℝ) (hd : IsModuleFPDimension (C := C) ℂ d)
    (hN : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ) :
    L.HasGradedCorner d := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ (FusionProduct ℂ C D)
  let := SimpleClass.fintype ℂ (γ.Component 1)
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h₀ : γ.neutralClasses.fpDim = fusionGlobalFPDim (C := C) ℂ ^ 2 := by
    rw [← γ.globalFPDim_neutral_eq, fusionGlobalFPDim_equivalence ℂ e,
      fusionProduct_globalFPDim, ← morita.globalFPDim, pow_two]
  apply L.hasGradedCorner_of_product d γ morita e
  intro J _
  obtain ⟨s, deg, fp⟩ := P.diagonal hd irr ss hN h₀ J
  obtain ⟨b, hb⟩ := norm J
  exact ⟨_, s, b, deg, hb, fp⟩

/-- Conditional Theorem 1.2 using a single odd product independent of
the choice of normalized module dimension vector. -/
theorem module_divisibility_of_oddProduct [FiniteAbelianCategory ℂ M] [LinearModuleCategory C M ℂ]
    (h : ∀ (E : Type 1) [Category.{0} E] [FusionCategory ℂ E], Divisibility E) :
    L.Divides ∧ (IsPseudoUnitary C → ∀ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d →
      (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ →
      ∀ (J : M) [Simple J], IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / d J)) :=
  L.module_divisibility h irr ss (L.hasGradedCorner_of_oddProduct P morita e irr ss norm)

end ModuleLink

end CatLib.Frobenius
