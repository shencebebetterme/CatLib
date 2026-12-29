/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:12:41 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.LineTrees
public import CatLib.FusionCategory.FusionChannels.LineDecomposition
public import CatLib.FusionCategory.FSymbol.OfSimples
public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms

/-! # From orthogonal recouplings to trivalent realizations

The homogeneous lines have canonical inclusions and projections. Their
trivalent basis is unital and its F-symbols are exactly the entries of
the recoupling table. Thus those entries can be used directly in gauge
and recognition results for abstract fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels
open CategoryTheory MonoidalCategory Limits FSymbol
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)
local notation "L" => GradedVec.line k

theorem lineIncl_zero {a b c : I} (h : ¬N.allows a b c) :
    N.lineIncl (k := k) a b c = 0 := by
  apply from_line_ext
  simp [lineTensorGenerator, pure, h]

theorem lineProj_zero {a b c : I} (h : ¬N.allows a b c) :
    N.lineProj (k := k) a b c = 0 := by
  apply N.lineTensor_ext_of_inclusions
  intro i hi
  rw [N.lineIncl_proj_off a b (show i ≠ c by rintro rfl; exact h hi),comp_zero]

theorem sum_lineProj_lineIncl (a b : I) :
    (∑ c, N.lineProj (k := k) a b c ≫ N.lineIncl a b c) = 𝟙 _ := by
  let e := Function.Embedding.subtype (fun c => N.allows a b c = true)
  have u (c : I) : N.allows a b c ↔ c ∈ Set.range e :=
    ⟨fun h => ⟨⟨c,h⟩,rfl⟩,fun ⟨i,hi⟩ => hi ▸ i.property⟩
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => N.allows a b c = true)]
  refine (congrArg₂ (· + ·) (N.lineProj_incl_total a b e u) (Finset.sum_eq_zero ?_)).trans
    (add_zero _)
  intro c _
  rw [N.lineIncl_zero c.property,comp_zero]

namespace Recoupling
variable {N} (A : N.Recoupling k)

/-- The actual line summands in the category of a recoupling. -/
def realization : Realization k A.Space (fun i j a => N.allows i j a) where
  X := L
  v := N.lineIncl
  w := N.lineProj
  coeff _ := endScalar k
  v_eq_zero _ _ _ h := N.lineIncl_zero h
  w_eq_zero _ _ _ h := N.lineProj_zero h
  v_w i j a h := (N.lineIncl_proj i j a).trans (ite_eq_left h)
  sum_w_v := N.sum_lineProj_lineIncl
  hom_eq_zero i j h f := by
    apply from_line_ext
    exact @Subsingleton.elim _ (GradedVec.line_off k h.symm) _ _
  eq_coeff_smul i f := (endScalar_smul_id_eq (GradedVec.line_scalars k i) f).symm
  coeff_smul_id i := endScalar_smul_id k (id_nonzero (L i))

theorem realization_generates : A.realization.Generates := by
  let := AdmitsLocallyFinite.ofExisting (C := A.Space) k
  let : HasSimpleBiproducts A.Space :=
    ⟨fun X => (hasSimpleBiproduct_iff X).mpr (GradedVec.semisimple k X)⟩
  apply A.realization.generates_of_decomposition
  apply nonempty_decomposition_of_simple (k := k)
  intro X h
  obtain ⟨a,⟨e⟩⟩ := @GradedVec.line_iso_simple k _ I X h
  exact ⟨a,⟨e.symm⟩⟩

theorem realization_unital : A.realization.IsUnital N.unit (Iso.refl _) where
  fusion_left a b := by simp [N.unit_left]
  fusion_right a b := by simp [N.unit_right]
  v_left a := by
    rw [Iso.refl_hom,id_whiskerRight,Category.comp_id]
    apply (cancel_mono (λ_ (A.realization.X a)).hom).mp
    rw [Iso.inv_hom_id]
    change N.lineIncl (k := k) N.unit a a ≫ N.leftUnitorHom (L a) = _
    rw [N.leftUnitorHom_line,N.lineIncl_proj,ite_eq_left (by simp [N.unit_left])]
    rfl
  v_right a := by
    rw [Iso.refl_hom,whiskerLeft_id,Category.comp_id]
    apply (cancel_mono (ρ_ (A.realization.X a)).hom).mp
    rw [Iso.inv_hom_id]
    change N.lineIncl (k := k) a N.unit a ≫ N.rightUnitorHom (L a) = _
    rw [N.rightUnitorHom_line,N.lineIncl_proj,ite_eq_left (by simp [N.unit_right])]
    rfl

private theorem entry (a b c d i j : I) (hj : N.allows b c j) (hd : N.allows a j d) :
    N.lineIncl i c d ≫ N.tensorHom (N.lineIncl a b i) (𝟙 (L c)) ≫
      assocHom A _ _ _ ≫ N.rightLineProj a b c d j = A.F a b c d i j • 𝟙 (L d) := by
  apply from_line_ext
  rw [component_comp,N.lineIncl_generator,component_comp,lineTensorGenerator,
    tensorHom_pure,N.lineIncl_generator,component_id,component_comp,component_smul_apply,
    component_id]
  exact N.rightLineProj_assoc A a b c d i j hj hd

/-- Recover the native coefficient table verbatim. -/
theorem realization_fSymbol : A.realization.fSymbol = A.F := by
  funext a b c d i j
  by_cases h : N.allows b c j ∧ N.allows a j d
  · have e := A.entry a b c d i j h.1 h.2
    exact (congrArg (endScalar k) e).trans (endScalar_smul_id k (id_nonzero (L d)) _)
  · rw [A.realization.fSymbol_supported.eq_zero (fun p => h p.2.2)]
    by_contra v
    have w := A.supported a b c d i j (Ne.symm v)
    simp only [Bool.and_eq_true] at w
    exact h ⟨w.1.2,w.2⟩

end Recoupling
end CatLib.FusionChannels
