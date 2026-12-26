/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:58:23 +08:00
-/
module
public import CatLib.FusionCategory.MugerCenterEmbedding

public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.Models.SuperVectorSpaces
public import CatLib.Models.FiniteGroupRepresentations.Dimension
public import CatLib.FusionCategory.Dimension.MugerCentralizer

/-! # Slight degeneracy and products over super vector spaces

We specify a braided tensor embedding `sVec → C` with image exactly the
Müger center. A relative decomposition `Z = X ⊠_{sVec} Y` is described
inside `Z` by complementary full braided subcategories over this center.
The conditions imply that the factors generate `Z`, their intersection
is the symmetric center, and `FPdim(X) FPdim(Y) = 2 FPdim(Z)`.

See Davydov–Nikshych–Ostrik, *On the structure of the Witt group of
braided fusion categories*, §§2.2, 2.5 and 5.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u

variable (k : Type u) [Field k] [CharZero k]

/-- Super vector spaces have global FP dimension `|ℤ/2| = 2`. -/
theorem SVec.globalFPDim [IsAlgClosed k] : fusionGlobalFPDim (C := SVec k) k = 2 := by
  refine (FiniteGroupRepresentations.globalFPDim k SuperVectorSpaces.ParityGroup.{u}).trans ?_
  simp [SuperVectorSpaces.ParityGroup, Nat.card_eq_fintype_card, ZMod.card]

/-- A specified equivalence between `sVec` and the Müger center, given as
a fully faithful braided functor into the ambient category. -/
abbrev SuperCenter (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear k C] := MugerCenterEmbedding k (SVec k) C

/-- Slight degeneracy means that `C′ ≃ᵇʳ sVec`. -/
def IsSlightlyDegenerate (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] [Linear k C] : Prop := Nonempty (SuperCenter k C)

/-- A choice of a super center exists exactly when the Müger center is equivalent to sVec. -/
theorem SuperCenter.slightlyDegenerate_iff {k C : Type*} [Field k] [CharZero k] [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] :
    IsSlightlyDegenerate k C ↔
      TensorCategory.IsBraidedEquivalent k (mugerCenter C).FullSubcategory (SVec k) :=
  MugerCenterEmbedding.nonempty_iff

namespace SuperWitt

/-- A slightly degenerate braided fusion category with its chosen symmetric center. -/
structure Model where
  C : Type (u+1)
  [cat : Category.{u} C]
  [fusion : BraidedFusionCategory k C]
  base : SuperCenter k C

attribute [instance] Model.cat Model.fusion

/-- The neutral model, with its own identity as the specified `sVec` embedding. -/
abbrev sVec : Model k where
  C := SVec k
  base := { LinearBraidedEmbedding.id k (SVec k) with
            transparent := fun X => ⟨fun _ => SymmetricCategory.symmetry X,
              fun _ => ⟨X,⟨Iso.refl _⟩⟩⟩ }

variable {k}

/-- Complementary braided embeddings into `Z`, with the symmetric center of
`X` transparent in the ambient category. The latter hypothesis distinguishes
the relative product from a modular extension containing both factors. -/
structure Product (X Y Z : Model k) where
  left : LinearBraidedEmbedding k X.C Z.C
  right : LinearBraidedEmbedding k Y.C Z.C
  centralizer : ∀ W, right.F.essImage W ↔ ∀ V, Centralizes (left.F.obj V) W
  base_transparent : ∀ V W, Centralizes (left.F.obj (X.base.F.obj V)) W

namespace Product
variable {X Y Z : Model k} (p : Product X Y Z)

/-- The two embeddings centralize one another. -/
theorem centralizes (V : X.C) (W : Y.C) : Centralizes (p.left.F.obj V) (p.right.F.obj W) :=
  (p.centralizer _).mp (p.right.F.obj_mem_essImage _) V

variable [IsAlgClosed k]

/-- The left fusion image in `Z`. -/
abbrev L := FusionImage.classes k p.left.F p.left.ff

/-- The right fusion image in `Z`. -/
abbrev R := FusionImage.classes k p.right.F p.right.ff

theorem centralizer_eq : p.L.centralizer = p.R :=
  FusionImage.centralizer_eq k p.left.F p.left.ff p.right.F p.right.ff p.centralizer

/-- The intersection consists of the transparent objects from the first factor. -/
theorem intersection :
    p.L ⊓ p.R = FusionImage.classes k (X.base.F ⋙ p.left.F) (X.base.ff.comp p.left.ff) := by
  apply SetLike.ext
  intro i
  change p.L.mem i ∧ p.R.mem i ↔ _
  rw [← p.L.simple_rep, ← p.R.simple_rep, FusionImage.property, FusionImage.property, p.centralizer]
  change _ ↔ (X.base.F ⋙ p.left.F).essImage i.rep
  constructor
  · rintro ⟨⟨V,⟨e⟩⟩,h⟩
    have tr := (X.base.transparent V).mpr fun W =>
      ((p.left.centralizes W V).mp ((h W).of_mono_right e.hom)).symm
    obtain ⟨U,⟨t⟩⟩ := tr
    exact ⟨U,⟨p.left.F.mapIso t ≪≫ e⟩⟩
  · rintro ⟨V,⟨e⟩⟩
    exact ⟨⟨X.base.F.obj V,⟨e⟩⟩, fun W => (p.base_transparent V _).symm.of_mono_right e.inv⟩

theorem intersection_le_center :
    p.L ⊓ p.R ≤ (⊤ : ClosedSimpleClasses k Z.C).centralizer := by
  rw [intersection, ← ClosedSimpleClasses.property_le_iff, ClosedSimpleClasses.centralizer,
    centralizerClasses_property]
  intro W h
  obtain ⟨V,⟨e⟩⟩ := (FusionImage.property _ _ _ W).mp h
  exact fun T _ => ((p.base_transparent V T).symm.of_mono_right e.inv).symm

variable [Fintype (SimpleClass Z.C)]

/-- The images generate all of `Z` under taking tensor products and summands. -/
theorem generate : p.L ⊔ p.R = ⊤ := by
  rw [← p.centralizer_eq, ClosedSimpleClasses.sup_centralizer_eq_centralizer_inf,
    p.centralizer_eq]
  exact top_unique ((ClosedSimpleClasses.le_centralizer_iff ..).mpr p.intersection_le_center)

include p in
/-- The dimension of the product is `FPdim(X) FPdim(Y) / 2`. -/
theorem fpDim : fusionGlobalFPDim (C := X.C) k * fusionGlobalFPDim (C := Y.C) k =
    fusionGlobalFPDim (C := Z.C) k * 2 := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := X.C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Y.C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := SVec k)
  let := Fintype.ofFinite (SimpleClass X.C)
  let := Fintype.ofFinite (SimpleClass Y.C)
  let := Fintype.ofFinite (SimpleClass (SVec k))
  have e := p.L.fpDim_mul_eq_sup_mul_inf p.R
  rw [p.generate, p.intersection, ClosedSimpleClasses.fpDim_top, FusionImage.fpDim,
    FusionImage.fpDim, FusionImage.fpDim, SVec.globalFPDim] at e
  exact e

end Product
end SuperWitt
end CatLib
