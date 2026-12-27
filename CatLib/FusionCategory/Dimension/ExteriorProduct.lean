/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 11:58:55 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicBasic
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Simples
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Variables

/-! # Intrinsic dimension of a Deligne product

A simple exterior product is a tensor product of two simple objects in the
target. Its squared norm is therefore the product of the two squared norms.
The argument works in arbitrary characteristic and needs no pivotal structure.
-/

public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

namespace FusionCenter
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    (F : C ⥤ E) (G : D ⥤ E) [F.Monoidal] [F.Additive] [F.Linear k]
    [G.Monoidal] [G.Additive] [G.Linear k]

/-- Squared norms multiply on simple pairs whose two factors have simple images. -/
theorem squaredNormOfIso_pair {X : C} {Y : D} {Z : E} [Simple Z]
    (hx : Simple (F.obj X)) (hy : Simple (G.obj Y)) (e : Z ≅ F.obj X ⊗ G.obj Y)
    (s : X ≅ (doubleDual C).obj X) (t : Y ≅ (doubleDual D).obj Y)
    (w : Z ≅ (doubleDual E).obj Z) :
    squaredNormOfIso k w = squaredNormOfIso k s * squaredNormOfIso k t := by
  let := AdmitsMultifusion.ofExisting k E
  let f := (TensorCategory.nonempty_iso_rightDual_rightDual k (F.obj X)).some
  let g := (TensorCategory.nonempty_iso_rightDual_rightDual k (G.obj Y)).some
  exact (squaredNormOfIso_tensor k e f g w).trans
    (congrArg₂ (· * ·) (squaredNormOfIso_map k F s f) (squaredNormOfIso_map k G t g))

/-- If the two images give all simple labels without repetitions, the intrinsic
dimension factors for arbitrary choices of double dual comparisons. -/
theorem categoricalDimOfIso_pair
    (hf : ∀ i : SimpleClass C, Simple (F.obj i.rep))
    (hg : ∀ j : SimpleClass D, Simple (G.obj j.rep))
    (e : SimpleClass C × SimpleClass D ≃ SimpleClass E)
    (rep : ∀ i j, (e (i,j)).rep ≅ F.obj i.rep ⊗ G.obj j.rep)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ j : SimpleClass D, j.rep ≅ (doubleDual D).obj j.rep)
    (w : ∀ l : SimpleClass E, l.rep ≅ (doubleDual E).obj l.rep) :
    categoricalDimOfIso k w = categoricalDimOfIso k s * categoricalDimOfIso k t := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  let := SimpleClass.fintype k E
  unfold categoricalDimOfIso
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    squaredNormOfIso_pair k F G (hf i) (hg j) (rep i j) (s i) (t j) (w _)

end FusionCenter

namespace TensorCategory
universe v
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {T : C × D ⥤ E} [T.Monoidal]

/-- Intrinsic global dimension is multiplicative for any monoidal Deligne product. -/
theorem IsDeligneProduct.globalDim_eq_mul (h : IsDeligneProduct k T) :
    globalDim k E = globalDim k C * globalDim k D := by
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  let := h.additive_fstFunctor
  let := h.linear_fstFunctor
  let := h.additive_sndFunctor
  let := h.linear_sndFunctor
  rw [FusionCategory.intrinsicDim_eq k C (simpleDoubleDualIso k),
    FusionCategory.intrinsicDim_eq k D (simpleDoubleDualIso k),
    FusionCategory.intrinsicDim_eq k E (simpleDoubleDualIso k)]
  refine categoricalDimOfIso_pair k (fstFunctor T) (sndFunctor T)
    (fun i => h.simple_obj (X := i.rep) (Y := 𝟙_ D) inferInstance (FusionCategory.simpleUnit k))
    (fun j => h.simple_obj (X := 𝟙_ C) (Y := j.rep) (FusionCategory.simpleUnit k) inferInstance)
    h.simpleEquiv (fun i j => ?_) _ _ _
  exact h.simpleEquivRepIso (i,j) ≪≫ T.mapIso ((ρ_ i.rep).symm.prod (λ_ j.rep).symm) ≪≫
    (Functor.Monoidal.μIso T (i.rep, 𝟙_ D) (𝟙_ C, j.rep)).symm

end TensorCategory
end CatLib
