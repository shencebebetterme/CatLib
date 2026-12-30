/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:09:57 +08:00
-/
module

public import CatLib.FusionCategory.LagrangianMorphisms
public import Mathlib.CategoryTheory.Skeletal

/-! # The embedding order on condensable algebras

For connected étale algebras in a braided fusion category, [A] ≤ [B] means
there exists a unital algebra map A → B. Every such map is a split monomorphism
on carriers. A map between objects of equal FP dimension is invertible,
which gives antisymmetry on algebra isomorphism classes.

This is the categorical order underlying Proposition II.11 of Gai,
Schafer-Nameki and Warman, *Twin Algebras: Condensable Algebras beyond Anyons*,
arXiv:2605.31602. The construction uses no group-theoretical presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits

section Dimensions
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- A split monomorphism X ↪ Y gives FPdim(X) ≤ FPdim(Y) by splitting
the kernel of a retraction Y ↠ X. -/
theorem fusionFPDim_le_of_splitMono {X Y : C} (f : X ⟶ Y) [IsSplitMono f] :
    fusionFPDim k X ≤ fusionFPDim k Y := by
  rw [fusionFPDim_kernel_add_of_epi k (retraction f)]
  exact le_add_of_nonneg_left (TensorCategory.FrobeniusPerron.FPdim_nonneg _)

/-- A split monomorphism X ↪ Y with FPdim(X) = FPdim(Y) is invertible. -/
theorem isIso_of_splitMono_of_fusionFPDim {X Y : C} (f : X ⟶ Y) [IsSplitMono f]
    (eq : fusionFPDim k X = fusionFPDim k Y) : IsIso f := by
  let := isIso_of_epi_of_fusionFPDim k (retraction f) eq.symm
  exact IsIso.of_mono_retraction f

end Dimensions

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A B : C} [MonObj A] [MonObj B]

namespace IsConnectedEtaleAlgebraObject
variable [IsAlgClosed k] (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B)
include ha hb

/-- If A → B is an algebra map between connected étale algebras,
then FPdim(A) ≤ FPdim(B). -/
theorem fpDim_le (f : A ⟶ B) [IsMonHom f] : fusionFPDim k A ≤ fusionFPDim k B := by
  let := ha.splitMono f hb.not_isZero
  exact fusionFPDim_le_of_splitMono k f

/-- An algebra map A → B between connected étale algebras with
FPdim(A) = FPdim(B) is invertible. -/
theorem isIso_of_fpDim (f : A ⟶ B) [IsMonHom f] (eq : fusionFPDim k A = fusionFPDim k B) :
    IsIso f := by
  let := ha.splitMono f hb.not_isZero
  exact isIso_of_splitMono_of_fusionFPDim k f eq

/-- If A and B admit algebra maps in both directions, then each such map
is invertible. The two maps need not be chosen as inverses. -/
theorem isIso_of_both_ways (f : A ⟶ B) (g : B ⟶ A) [IsMonHom f] [IsMonHom g] : IsIso f :=
  ha.isIso_of_fpDim hb f ((ha.fpDim_le hb f).antisymm (hb.fpDim_le ha g))

end IsConnectedEtaleAlgebraObject

variable (k C) in
/-- The full subcategory of monoid objects cut out by connected étaleness,
including the condition dim Hom(𝟙,A) = 1. -/
def condensableAlgebras : ObjectProperty (Mon C) :=
  fun M => IsConnectedEtaleAlgebraObject k M.X

variable (k C) in
/-- Algebra isomorphism classes of connected étale algebras in C.
The thin skeleton records existence of maps, so [A] ≤ [B] iff A embeds in B. -/
abbrev CondensableAlgebraClass := ThinSkeleton (condensableAlgebras k C).FullSubcategory

namespace CondensableAlgebraClass

/-- Forget the connected étale condition, retaining the algebra object. -/
def toAlgebra : CondensableAlgebraClass k C ↪ Skeleton (Mon C) where
  toFun := Quotient.lift (fun X : (condensableAlgebras k C).FullSubcategory => toSkeleton X.obj)
    (by
      rintro _ _ ⟨i⟩
      exact congr_toSkeleton_of_iso ((condensableAlgebras k C).ι.mapIso i))
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro A B h
    obtain ⟨e⟩ := (toSkeleton_eq_toSkeleton_iff (X := A.obj) (Y := B.obj)).mp h
    exact Quotient.sound ⟨ObjectProperty.isoMk _ e⟩

/-- The class [A] of a connected étale algebra. -/
def of (ha : IsConnectedEtaleAlgebraObject k A) : CondensableAlgebraClass k C :=
  ThinSkeleton.mk ⟨Mon.mk A, ha⟩

@[simp] theorem toAlgebra_of (ha : IsConnectedEtaleAlgebraObject k A) :
    toAlgebra (of ha) = toSkeleton (Mon.mk A) := rfl

/-- [A] ≤ [B] iff there is a unital algebra map A → B. -/
theorem of_le_of_iff (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B) :
    of ha ≤ of hb ↔ ∃ f : A ⟶ B, IsMonHom f := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.hom.hom, f.hom.isMonHom_hom⟩
  · rintro ⟨f, hf⟩
    exact ⟨ObjectProperty.homMk (Mon.ofHom f)⟩

/-- The order is precisely algebra embedding, [A] ≤ [B] iff A ↪ B.
The carrier monomorphism even admits a retraction in C. -/
theorem of_le_of_iff_embedding (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B) :
    of ha ≤ of hb ↔ ∃ f : A ⟶ B, IsMonHom f ∧ Mono f := by
  rw [of_le_of_iff]
  constructor
  · rintro ⟨f, hf⟩
    let := ha.splitMono f hb.not_isZero
    exact ⟨f, hf, inferInstance⟩
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf⟩

/-- [A] = [B] iff A ≅ B as algebra objects. -/
theorem of_eq_of_iff (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B) :
    of ha = of hb ↔ Nonempty (Mon.mk A ≅ Mon.mk B) := by
  rw [← toAlgebra.injective.eq_iff, toAlgebra_of, toAlgebra_of, toSkeleton_eq_toSkeleton_iff]

variable [IsAlgClosed k]

/-- Algebra embeddings in both directions force [A] = [B]. -/
instance : PartialOrder (CondensableAlgebraClass k C) :=
  { ThinSkeleton.preorder _ with
    le_antisymm := Quotient.ind₂ (by
      rintro A B ⟨f⟩ ⟨g⟩
      have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
      have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
      let := ha.isIso_of_both_ways hb f.hom.hom g.hom.hom
      exact Quotient.sound ⟨ObjectProperty.isoMk _ (Mon.mkIso' (asIso f.hom.hom))⟩) }

/-- The weight [A] ↦ FPdim(A) on the embedding poset. -/
def fpDim : CondensableAlgebraClass k C → ℝ :=
  Quotient.lift (fun A : (condensableAlgebras k C).FullSubcategory => fusionFPDim k A.obj.X)
    (by
      rintro _ _ ⟨e⟩
      exact fusionFPDim_iso k (((condensableAlgebras k C).ι ⋙ Mon.forget C).mapIso e))

omit [IsAlgClosed k] in
@[simp] theorem fpDim_of (ha : IsConnectedEtaleAlgebraObject k A) :
    fpDim (of ha) = fusionFPDim k A := rfl

/-- The FP dimensions strictly increase along proper algebra embeddings. -/
theorem strictMono_fpDim : StrictMono (fpDim (k := k) (C := C)) := by
  intro X Y
  refine Quotient.inductionOn₂ X Y ?_
  intro A B h
  obtain ⟨f⟩ := h.le
  have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
  have hb : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
  refine lt_of_le_of_ne (ha.fpDim_le hb f.hom.hom) fun eq => ?_
  let := ha.isIso_of_fpDim hb f.hom.hom eq
  exact h.ne (Quotient.sound ⟨ObjectProperty.isoMk _ (Mon.mkIso' (asIso f.hom.hom))⟩)

/-- [A] < [B] iff A embeds into B and FPdim(A) < FPdim(B). -/
theorem of_lt_of_iff (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B) :
    of ha < of hb ↔ (∃ f : A ⟶ B, IsMonHom f) ∧ fusionFPDim k A < fusionFPDim k B := by
  constructor
  · exact fun h => ⟨(of_le_of_iff ha hb).mp h.le, strictMono_fpDim h⟩
  · rintro ⟨f, lt⟩
    exact lt_of_le_of_ne ((of_le_of_iff ha hb).mpr f) fun h => lt.ne (congrArg fpDim h)

end CondensableAlgebraClass
end CatLib
