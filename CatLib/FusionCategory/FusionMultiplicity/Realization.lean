/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:34:50 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.VertexBiproduct
public import CatLib.FusionCategory.FSymbol.OfSimples
public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms

/-! # Trivalent realizations of single-slot recouplings

A single multiplicity slot gives the canonical vertices of a
multiplicity-free realization. The trivalent basis is unital and its
F-symbols are the entries of the supplied recoupling, with no
orthogonality or unitarity assumption. -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory Limits FSymbol CatLib.FusionChannels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : Rules I Unit)

theorem vertexProj_eq_zero (k : Type) [Field k] {a b c : I} (h : ¬N.allows a b c ()) :
    N.vertexProj k a b c = 0 := by
  apply N.vertex_ext
  intro i hi
  rw [N.vertex_proj_off k a b _ _ (show i ≠ c by rintro rfl; exact h hi),comp_zero]

theorem sum_vertexProj_vertex (k : Type) [Field k] (a b : I) :
    (∑ c, N.vertexProj k a b c ≫ N.vertex k a b c) = 𝟙 _ := by
  apply N.vertex_ext
  intro c hc
  rw [Preadditive.comp_sum,Finset.sum_eq_single c]
  · rw [← Category.assoc,N.vertex_proj k a b c hc,Category.id_comp,Category.comp_id]
  · intro i _ hi
    rw [← Category.assoc,N.vertex_proj_off k a b _ _ hi.symm,zero_comp]
  simp

namespace Recoupling
variable {N} (A : N.Recoupling k) {M : I → I → I → Prop}
    (h : ∀ a b c, N.allows a b c () ↔ M a b c)

/-- Regard a single-slot fusion system as a labelled realization. -/
def realization : Realization k A.Space M where
  X := A.simpleLine
  v := A.vertex
  w := A.vertexProj
  coeff _ := endScalar k
  v_eq_zero a b c e := N.vertex_eq_zero k a b c (mt (h ..).mp e)
  w_eq_zero _ _ _ e := N.vertexProj_eq_zero k (mt (h ..).mp e)
  v_w a b c e := N.vertex_proj k a b c ((h ..).mpr e)
  sum_w_v := N.sum_vertexProj_vertex k
  hom_eq_zero i j e f := by
    apply from_line_ext
    exact @Subsingleton.elim _ (GradedVec.line_off k e.symm) _ _
  eq_coeff_smul i f := (endScalar_smul_id_eq (GradedVec.line_scalars k i) f).symm
  coeff_smul_id i := endScalar_smul_id k (id_nonzero (GradedVec.line k i))

theorem realization_generates : (A.realization h).Generates := by
  let := AdmitsLocallyFinite.ofExisting (C := A.Space) k
  let : HasSimpleBiproducts A.Space :=
    ⟨fun X => (hasSimpleBiproduct_iff X).mpr (GradedVec.semisimple k X)⟩
  apply (A.realization h).generates_of_decomposition
  apply nonempty_decomposition_of_simple (k := k)
  intro X hx
  obtain ⟨a,⟨e⟩⟩ := @GradedVec.line_iso_simple k _ I X hx
  exact ⟨a,⟨e.symm⟩⟩

theorem realization_unital : (A.realization h).IsUnital N.unit (Iso.refl _) where
  fusion_left a b := by rw [← h]; simp [N.unit_left]
  fusion_right a b := by rw [← h]; simp [N.unit_right]
  v_left a := by
    rw [Iso.refl_hom,id_whiskerRight,Category.comp_id]
    change N.vertex k N.unit a a = (N.leftUnitor _).inv
    apply from_line_ext
    rw [vertex_generator,leftUnitor_inv_apply]
    rfl
  v_right a := by
    rw [Iso.refl_hom,whiskerLeft_id,Category.comp_id]
    change N.vertex k a N.unit a = (N.rightUnitor _).inv
    apply from_line_ext
    rw [vertex_generator,rightUnitor_inv_apply]
    rfl

/-- The coefficients in the canonical realization reproduce the given
associator table, including the zero entries. -/
theorem realization_fSymbol : (A.realization h).fSymbol = A.coeff := by
  funext a b c d i j
  by_cases h' : M b c j ∧ M a j d
  · apply A.right_coeff_unique (Equiv.refl I) a b c d j
      ((h ..).mpr h'.1) ((h ..).mpr h'.2) ((A.realization h).fSymbol a b c d i)
      (A.coeff a b c d i)
    exact ((A.realization h).assoc_hom a b c d i).symm.trans (A.vertex_assoc a b c d i)
  · rw [(A.realization h).fSymbol_supported.eq_zero (fun p => h' p.2.2)]
    by_contra v
    have w := (A.supportF a b c d (i,(),()) (j,(),()) (Ne.symm v)).2
    exact h' (by simpa only [rightValid,Bool.and_eq_true,h] using w)

end Recoupling
end CatLib.FusionMultiplicity.Rules
