/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:17:05 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.Dimension.Join
public import CatLib.FusionCategory.NondegenerateImage

/-! # Complementarity from centralization and dimension

Two commuting tensor embeddings into a nondegenerate fusion category have
complementary images if their dimensions multiply to the ambient dimension.
Neither source category is required to carry a chosen braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C D E : Type*}
  [Category* C] [Category* D] [Category* E] [FusionCategory k C] [FusionCategory k D]
  [BraidedFusionCategory k E]
  (F : C ⥤ E) [F.Additive] [F.Linear k] [F.Monoidal] (ff : F.FullyFaithful)
  (G : D ⥤ E) [G.Additive] [G.Linear k] [G.Monoidal] (gg : G.FullyFaithful)

/-- Testing against the objects `F(X)` suffices to characterize the centralizer
of the whole fusion image. -/
theorem centralizer_property (W : E) :
    (classes k F ff).centralizer.property W ↔ ∀ V, Centralizes (F.obj V) W := by
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
  constructor
  · exact fun h V => (h _ ((property k F ff _).mpr (F.obj_mem_essImage _))).symm
  · intro h U hu
    obtain ⟨V,⟨e⟩⟩ := (property k F ff U).mp hu
    exact (h V).symm.of_mono_right e.inv

include ff gg in
/-- In a nondegenerate ambient category, commuting embeddings `F,G` with
`FPdim(C) FPdim(D) = FPdim(E)` satisfy `im(G) = im(F)′`. -/
theorem centralizer_of_globalFPDim [CharZero k] (nd : IsMugerNondegenerate E)
    (comm : ∀ V W, Centralizes (F.obj V) (G.obj W))
    (dim : fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k =
      fusionGlobalFPDim (C := E) k) (W : E) :
    G.essImage W ↔ ∀ V, Centralizes (F.obj V) W := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := E)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass D)
  let := Fintype.ofFinite (SimpleClass E)
  have le : classes k G gg ≤ (classes k F ff).centralizer := by
    rw [← ClosedSimpleClasses.property_le_iff]
    intro U hu
    obtain ⟨Y,⟨e⟩⟩ := (property k G gg U).mp hu
    exact (centralizer_property k F ff U).mpr fun X => (comm X Y).of_mono_right e.inv
  have eq : classes k G gg = (classes k F ff).centralizer := by
    by_contra ne
    have lt := ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne le ne)
    have h := mul_lt_mul_of_pos_left lt (classes k F ff).fpDim_pos
    rw [(classes k F ff).fpDim_mul_centralizer_of_ambient_nondegenerate nd,
      fpDim, fpDim, dim] at h
    exact lt_irrefl _ h
  rw [← property k G gg, eq, centralizer_property]

end CatLib.FusionImage
