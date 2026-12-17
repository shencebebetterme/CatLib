/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:17:36 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Quotient
public import CatLib.FusionCategory.Dimension.MultifusionBlock
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # Diagonal blocks in quotients of pointed fusion categories

A simple object of a multifusion quotient of a pointed category is a direct
summand of an invertible object. In a diagonal block, tensoring a simple by
such a summand preserves simplicity. The largest simple FP dimension in the
block then bounds the FP dimension of the summand by one.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
section Semisimple
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- Dominance and semisimplicity place each simple in the image of a
single simple summand of a source object. -/
theorem IsDominant.exists_simple_retract_of_semisimple
    (src : ∀ X : C, IsFiniteSemisimple X) (tgt : ∀ X : D, IsFiniteSemisimple X)
    (F : C ⥤ D) [F.Additive] (dom : IsDominant F)
    (Y : D) [Simple Y] : ∃ i : SimpleClass C, Nonempty (Retract Y (F.obj i.rep)) := by
  obtain ⟨X,W,f,g,hf,hg⟩ := dom Y
  let := (tgt W).isSplitEpi g
  let m := section_ g ≫ f
  have nm : m ≠ 0 := by
    intro zero
    have z : section_ g = 0 := (cancel_mono f).mp (by simpa using zero)
    exact id_nonzero Y (by simpa [z] using (IsSplitEpi.id g).symm)
  obtain ⟨n,v,⟨e⟩⟩ := (src X).exists_rep_decomposition
  let q := F.mapIso e ≪≫ F.mapBiproduct (fun j => (v j).rep)
  have existsComponent : ∃ j, m ≫ q.hom ≫ biproduct.π _ j ≠ 0 := by
    by_contra! h
    apply nm
    apply (cancel_mono q.hom).mp
    apply biproduct.hom_ext
    intro j
    simpa using h j
  obtain ⟨j,nz⟩ := existsComponent
  obtain ⟨r,hr⟩ := (tgt _).simple_map_retract nz
  exact ⟨v j, ⟨⟨_,r,hr⟩⟩⟩

end Semisimple

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [MultifusionCategory k D]

namespace BlockMorita
variable [IsAlgClosed k] {U : D} [Simple U] (u : Retract U (𝟙_ D))
attribute [local instance] blockFusion

/-- Tensoring in a diagonal fusion block by a retract of an ambient
invertible object carries simple objects to simple objects if that retract
is nonzero. -/
theorem simple_tensor_of_ambient_retract {X : Block u u} [Simple X]
    {V : D} (inv : IsTensorInvertible V) (r : Retract X.obj V) (Y : Block u u) [Simple Y] :
    Simple (Y ⊗ X) := by
  let := simple_diagonal_obj k u Y
  let := inv.isEquivalence_tensorRight
  let : Simple (Y.obj ⊗ V) := simple_obj (tensorRight V) Y.obj
  let : Simple ((tensorLeft Y.obj).obj V) := inferInstanceAs (Simple (Y.obj ⊗ V))
  let a := r.map (tensorLeft Y.obj)
  have dim (W : Block u u) [Simple W] : 0 < fusionFPDim k W := by
    rw [← fusionFPDim_iso k (SimpleClass.repOfIso W)]
    exact fusionFPDim_rep_pos k _
  have nonzero : ¬ IsZero (Y ⊗ X) := by
    intro z
    have h := fusionFPDim_of_isZero k z
    rw [fusionFPDim_tensor] at h
    exact (mul_pos (dim Y) (dim X)).ne' h
  have nz : a.i ≠ 0 := by
    intro z
    apply nonzero
    rw [IsZero.iff_id_eq_zero]
    apply (block u u).hom_ext
    change 𝟙 (Y.obj ⊗ X.obj) = 0
    simpa [z] using a.retract.symm
  let := isIso_of_mono_of_nonzero (f := a.i) nz
  let : Simple ((Y ⊗ X).obj) := Simple.of_iso (asIso a.i)
  let := blockFusion k u
  let P := block u u
  let (Z : Block u u) : Projective Z := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k) (C := Block u u)) Z
  let : PreservesFiniteLimits P.ι := (exact_of_all_projective P.ι).1
  exact @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ (Y ⊗ X)
    (inferInstanceAs (Simple ((Y ⊗ X).obj)))

/-- The diagonal components of an arbitrary multifusion quotient of a
pointed fusion category are pointed. This handles quotients with nonsimple
units as in the proof of EGNO 9.7.9. -/
theorem pointed_of_dominant_pointed (F : C ⥤ D) [F.Additive] [F.Monoidal]
    (dom : IsDominant F) (pt : IsPointedTensorCategory (C := C)) :
    IsPointedTensorCategory (C := Block u u) := by
  let := SimpleClass.fintype k (Block u u)
  intro X simple
  let i := SimpleClass.of X
  let := simple_diagonal_obj k u i.rep
  obtain ⟨j,⟨r⟩⟩ := IsDominant.exists_simple_retract_of_semisimple
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k)) F dom i.rep.obj
  have inv := (pt j.rep inferInstance).map F
  let : Nonempty (SimpleClass (Block u u)) := ⟨i⟩
  obtain ⟨t,_,maximal⟩ := Finset.exists_max_image Finset.univ
    (fun a : SimpleClass (Block u u) => fusionFPDim k a.rep) Finset.univ_nonempty
  let Y := t.rep ⊗ i.rep
  let : Simple Y := simple_tensor_of_ambient_retract k u inv r t.rep
  have bound := maximal (SimpleClass.of Y) (Finset.mem_univ _)
  change fusionFPDim k (SimpleClass.of Y).rep ≤ fusionFPDim k t.rep at bound
  rw [fusionFPDim_iso k (SimpleClass.repOfIso Y)] at bound
  change fusionFPDim k (t.rep ⊗ i.rep) ≤ _ at bound
  rw [fusionFPDim_tensor] at bound
  have le : fusionFPDim k i.rep ≤ 1 :=
    (le_of_mul_le_mul_left (by simpa using bound) (fusionFPDim_rep_pos k t))
  have ge := one_le_fusionFPDim_sq k i
  have nonneg := (fusionFPDim_rep_pos k i).le
  exact (tensorInvertible_of_fusionFPDim_sq k i (by nlinarith)).of_iso (SimpleClass.repOfIso X)

end BlockMorita
end CatLib
