/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:47:33 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalImage
public import CatLib.FusionCategory.NondegenerateImage

/-! # Intrinsic dimensions of complementary fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {A B E : Type*}
    [Category* A] [Category* B] [Category* E] [FusionCategory k A] [FusionCategory k B]
    [BraidedFusionCategory k E]

/-- If the full tensor image of `G` is the centralizer of the full tensor image of `F`
in a nondegenerate category, their intrinsic dimensions multiply to the ambient one. -/
theorem categoricalDim_mul_of_centralizer
    (F : A ⥤ E) [F.Monoidal] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (G : B ⥤ E) [G.Monoidal] [G.Additive] [G.Linear k] (gg : G.FullyFaithful)
    (nd : IsMugerNondegenerate E) (test : ∀ W, G.essImage W ↔ ∀ X, Centralizes (F.obj X) W)
    (a : ∀ i : SimpleClass A, i.rep ≅ (doubleDual _).obj i.rep)
    (b : ∀ i : SimpleClass B, i.rep ≅ (doubleDual _).obj i.rep)
    (e : ∀ i : SimpleClass E, i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k e = categoricalDimOfIso k a * categoricalDimOfIso k b := by
  let := SimpleClass.fintype k E
  have eq := (classes k F ff).categoricalDim_mul_centralizer_eq_ambient e
  rw [(isMugerNondegenerate_iff_centralizer_top k).mp nd,
    inf_eq_right.mpr (ClosedSimpleClasses.trivial_le _), ClosedSimpleClasses.categoricalDim_trivial, mul_one,
    centralizer_eq k F ff G gg test, categoricalDim k F ff a, categoricalDim k G gg b] at eq
  exact eq.symm

end CatLib.FusionImage
