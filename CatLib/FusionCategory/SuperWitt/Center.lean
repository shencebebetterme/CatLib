/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:00:11 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Basic
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.Center.FPDimension

/-! # Relative centers over super vector spaces

For a fusion category `A` over `sVec` via `j : sVec → Z(A)`, the relative
center `Z_{sVec}(A)` is the full subcategory `j(sVec)′ ⊆ Z(A)`. It has
Müger center `j(sVec)` by double centralization and global dimension
`FPdim(A)² / 2`. See Davydov–Nikshych–Ostrik, §§2.4 and 5.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

namespace Complement
variable {D : Type (u+1)} [Category.{u} D] [BraidedFusionCategory k D]
  (j : LinearBraidedEmbedding k (SVec k) D)

/-- The centralizer of the image of `sVec`. -/
abbrev sub := (FusionImage.classes k j.F j.ff).centralizer

theorem mem (Z : D) : (sub j).property Z ↔ ∀ V, Centralizes Z (j.F.obj V) := by
  rw [sub, ClosedSimpleClasses.centralizer, centralizerClasses_property]
  constructor
  · exact fun h V => h _ ((FusionImage.property k j.F j.ff _).mpr (j.F.obj_mem_essImage _))
  · intro h W hw
    obtain ⟨V,⟨e⟩⟩ := (FusionImage.property k j.F j.ff W).mp hw
    exact (h V).of_mono_right e.inv

theorem contains (V : SVec k) : (sub j).property (j.F.obj V) :=
  (mem j _).mpr fun W => (j.centralizes V W).mpr (SymmetricCategory.symmetry V W)

variable [Fintype (SimpleClass D)]

/-- In a nondegenerate ambient category, the centralizer of `sVec`
has exactly this copy of `sVec` as its symmetric center. -/
def superCenter (nd : IsMugerNondegenerate D) : SuperCenter k (sub j).Category where
  toLinearBraidedEmbedding := j.restrict (sub j).property (contains j)
  transparent W := by
    rw [j.restrict_essImage]
    constructor
    · rintro ⟨V,⟨e⟩⟩ U
      apply (centralizes_map_iff (sub j).property.ι W U).mp
      exact (((mem j _).mp U.property V).of_mono_right e.inv).symm
    · intro h
      apply (FusionImage.property k j.F j.ff W.obj).mp
      rw [← (FusionImage.classes k j.F j.ff).doubleCentralizer_of_ambient_nondegenerate nd]
      change (sub j).centralizer.property W.obj
      rw [ClosedSimpleClasses.centralizer, centralizerClasses_property]
      exact fun U hu => (centralizes_map_iff (sub j).property.ι W ⟨U,hu⟩).mpr (h _)

/-- The actual full braided fusion subcategory `j(sVec)′`. -/
abbrev model (nd : IsMugerNondegenerate D) : Model k := by
  letI := (sub j).fusionCategory
  exact { C := (sub j).Category
          fusion := BraidedFusionCategory.ofExisting k (sub j).Category
          base := superCenter j nd }

theorem fpDim (nd : IsMugerNondegenerate D) :
    2 * fusionGlobalFPDim (C := (model j nd).C) k = fusionGlobalFPDim (C := D) k := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := SVec k)
  let := Fintype.ofFinite (SimpleClass (SVec k))
  have h := (FusionImage.classes k j.F j.ff).fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rw [FusionImage.fpDim, SVec.globalFPDim] at h
  exact h

end Complement

/-- A central `sVec`-action for which the underlying functor to `A`
is a tensor embedding, as required for a fusion category over `sVec`. -/
structure Over (k : Type u) [Field k] [CharZero k] (A : Type (u+1))
    [Category.{u} A] [FusionCategory k A] where
  j : LinearBraidedEmbedding k (SVec k) (Center A)
  faithfulUnderlying : (j.F ⋙ Center.forget A).FullyFaithful

namespace Over
variable {A : Type (u+1)} [Category.{u} A] [FusionCategory k A] (T : Over k A)

/-- The relative center `Z_{sVec}(A) ⊆ Z(A)` with the inherited tensor structure. -/
def center : Model k := by
  letI := FusionCategory.center k A
  letI := BraidedFusionCategory.ofExisting k (Center A)
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := Center A)
  letI := Fintype.ofFinite (SimpleClass (Center A))
  exact Complement.model (D := Center A) T.j (isMugerNondegenerate_center k (C := A))

/-- Relative centers have half the global dimension of the ordinary Drinfeld center. -/
theorem center_fpDim : 2 * fusionGlobalFPDim (C := T.center.C) k =
    fusionGlobalFPDim (C := A) k ^ 2 := by
  let := FusionCategory.center k A
  let := BraidedFusionCategory.ofExisting k (Center A)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center A)
  let := Fintype.ofFinite (SimpleClass (Center A))
  exact (Complement.fpDim (D := Center A) T.j (isMugerNondegenerate_center k (C := A))).trans
    (globalFPDim_center_of_fusion k (C := A))

end Over
end CatLib.SuperWitt
