/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:45:21 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Minimal
public import CatLib.FusionCategory.Fermionic.PseudoUnitary
public import CatLib.FusionCategory.Fermionic.Four

/-! # Equality of intrinsic dimensions for the two modular closures -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ} (i : LinearBraidedEmbedding ℂ B.C X.C)
variable (h : SuperWitt.IsMinimalExtension B X i)
local notation "H" => isFermion i
local notation "F" => includePiece (H) X.nd
local notation "L" => labels (H) X.nd

include h

theorem global :
    fusionGlobalFPDim (C := (model i).C) ℂ = fusionGlobalFPDim (C := X.C) ℂ :=
  ((SuperWitt.isMinimalExtension_iff _).mp (minimal i h)).symm.trans
    ((SuperWitt.isMinimalExtension_iff _).mp h)

/-- The common even sector also identifies the two intrinsic dimensions,
independently of pseudo-unitarity. -/
theorem globalDim_eq :
    TensorCategory.globalDim ℂ (model i).C = TensorCategory.globalDim ℂ X.C :=
  (minimal i h).globalDim_eq.trans h.globalDim_eq.symm

/-- Zesting preserves and reflects pseudo-unitarity since both extensions
have the same neutral component. -/
theorem pseudoUnitary_iff : IsPseudoUnitary (model i).C ↔ IsPseudoUnitary X.C := by
  have a : Extends B X := ⟨i,h⟩
  have b : Extends B (model i) := ⟨marking i,minimal i h⟩
  exact b.pseudoUnitary_iff.trans a.pseudoUnitary_iff.symm

theorem pseudoUnitary (pu : IsPseudoUnitary X.C) : IsPseudoUnitary (model i).C :=
  (pseudoUnitary_iff i h).mpr pu

theorem fpEven (Y : Piece (isFermion i)) (t : Centralizes (fermion i) Y.obj) :
    fusionFPDim ℂ ((F).obj Y) = fusionFPDim ℂ Y.obj := by
  obtain ⟨V,⟨e⟩⟩ := ((B.base.minimal_iff i).mp h Y.obj).mpr (centralizes_sVec (B.base.toLinearBraidedEmbedding.trans i) _ t)
  let q : (marking i).F.obj V ≅ (F).obj Y :=
    (F).mapIso (Piece.iso (X := even (H) _ (neutral i V)) e)
  rw [← fusionFPDim_iso ℂ q,← fusionFPDim_iso ℂ e,
    fusionFPDim_map ℂ (marking i).F (fun A B => (Functor.Monoidal.μIso _ A B).symm)
      (Functor.Monoidal.εIso _).symm,
    fusionFPDim_map ℂ i.F (fun A B => (Functor.Monoidal.μIso _ A B).symm)
      (Functor.Monoidal.εIso _).symm]

omit h in
theorem fpLine : fusionFPDim ℂ (fermion i) = 1 := by
  let := (H).simple
  have a := fusionFPDim_rep_pos ℂ (SimpleClass.of (fermion i))
  rw [fusionFPDim_iso ℂ (SimpleClass.repOfIso _)] at a
  have s := fusionFPDim_iso ℂ (H).square.some
  rw [fusionFPDim_tensor,fusionFPDim_unit] at s
  nlinarith

theorem fp (j : SimpleClass X.C) :
    fusionFPDim ℂ ((L) j).rep = fusionFPDim ℂ j.rep := by
  let A := label (H) j
  have s := fpEven i h (A ⊗ A) (ScalarMonodromy.one_iff.mp (by
    have d := (A ⊗ A).degree
    change ScalarMonodromy (sign (A.odd ^^ A.odd)) _ _ at d
    simpa [sign] using d))
  rw [← fusionFPDim_iso ℂ (Functor.Monoidal.μIso (F) A A),fusionFPDim_tensor] at s
  have w : fusionFPDim ℂ (A ⊗ A).obj = fusionFPDim ℂ j.rep * fusionFPDim ℂ j.rep := by
    change fusionFPDim ℂ (tensor (fermion i) A.odd A.odd j.rep j.rep) = _
    cases A.odd <;> simp [tensor,fusionFPDim_tensor,fpLine i]
  rw [w] at s
  have a := fusionFPDim_rep_pos ℂ ((L) j)
  rw [fusionFPDim_iso ℂ (repIso (H) X.nd j)] at a ⊢
  change 0 < fusionFPDim ℂ ((F).obj A) at a
  change fusionFPDim ℂ ((F).obj A) = _
  nlinarith [fusionFPDim_rep_pos ℂ j]

end CatLib.Fermionic.Zest
