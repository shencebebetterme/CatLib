/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:34:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Epimorphism
public import CatLib.FusionCategory.Dimension.TensorAdjunction
public import CatLib.CategoryTheory.Abelian.Subquotients
public import CatLib.CategoryTheory.Semisimple.RightAdjoint
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-! # Recognizing tensor equivalences by dominance and FP dimension

For a dominant tensor functor `F : C → D` with right adjoint `U`, the counit gives
`FPdim(Uj) ≥ FPdim(j)` for every simple `j`. Equality of global dimensions forces
each of these inequalities to be an equality, hence every counit to be invertible.
See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, Proposition 6.3.4.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Dominance means that every target is a subquotient of an image.
When all targets are injective, extending from the subobject gives
an epimorphic counit `F(UY) → Y`. -/
theorem IsDominant.epi_counit {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {U : D ⥤ C} (dom : IsDominant F) (a : F ⊣ U) (Y : D) [Injective Y] : Epi (a.counit.app Y) := by
  obtain ⟨X, S, i, p, hi, hp⟩ := dom Y
  let b := Injective.factorThru p i
  have e : Epi b := epi_of_epi_fac (Injective.comp_factorThru p i)
  exact epi_of_epi_fac ((a.homEquiv X Y).symm_apply_apply b)

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal]

include k in
/-- An additive tensor functor between split fusion categories is faithful.
`FPdim(FX) = FPdim(X)` detects the zero object, and exactness detects zero maps. -/
theorem faithful_of_fusionTensorFunctor : F.Faithful := by
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  obtain ⟨_, _⟩ := exact_of_all_projective F
  apply faithful_of_detects_zero
  intro X z
  by_contra h
  have pos := fusionFPDim_pos_of_nonzero k X h
  have eq := fusionFPDim_map k F (fun A B => (Functor.Monoidal.μIso F A B).symm)
    (Functor.Monoidal.εIso F).symm X
  rw [fusionFPDim_of_isZero k z] at eq
  exact pos.ne' eq.symm

/-- The counit of a dominant tensor functor gives `FPdim(Y) ≤ FPdim(UY)`
for its right adjoint `U`. -/
theorem fusionFPDim_le_adjoint_of_dominant {U : D ⥤ C} (dom : IsDominant F)
    (a : F ⊣ U) (Y : D) : fusionFPDim k Y ≤ fusionFPDim k (U.obj Y) := by
  let : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Y
  let : Injective Y := injective_of_projective Y
  let := dom.epi_counit a Y
  have eq := fusionFPDim_kernel_add_of_epi k (a.counit.app Y)
  change fusionFPDim k (F.obj (U.obj Y)) = _ + fusionFPDim k Y at eq
  rw [fusionFPDim_map k F (fun A B => (Functor.Monoidal.μIso F A B).symm)
    (Functor.Monoidal.εIso F).symm] at eq
  rw [eq]
  exact le_add_of_nonneg_left (TensorCategory.FrobeniusPerron.FPdim_nonneg _)

/-- EGNO 6.3.4 for fusion categories. Dominance bounds the dimension of the
target by the dimension of the source. -/
theorem globalFPDim_le_of_dominant [F.Linear k] (dom : IsDominant F) :
    fusionGlobalFPDim (C := D) k ≤ fusionGlobalFPDim (C := C) k := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k D
  obtain ⟨U, ⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  rw [fusionGlobalFPDim_adjoint_sum k a, fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass D))]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (fusionFPDim_le_adjoint_of_dominant k F dom a j.rep)
    (fusionFPDim_rep_pos k j).le

/-- A dominant linear tensor functor `C → D` between fusion categories over an algebraically closed field is an
equivalence precisely when `FPdim(C) = FPdim(D)`. -/
theorem isEquivalence_iff_globalFPDim_of_dominant [F.Linear k] (dom : IsDominant F) :
    F.IsEquivalence ↔ fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  constructor
  · intro _
    let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
    let : F.asEquivalence.functor.Additive := inferInstanceAs F.Additive
    let : F.asEquivalence.functor.Linear k := inferInstanceAs (F.Linear k)
    exact fusionGlobalFPDim_equivalence k F.asEquivalence
  intro dim
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := Fintype.ofFinite (SimpleClass D)
  obtain ⟨U, ⟨a⟩⟩ := SemisimpleAdjoint.exists_rightAdjoint k F
  let := a.isRightAdjoint
  let := Functor.additive_of_preserves_binary_products U
  let (Y : D) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Y
  let (Y : D) : Injective Y := injective_of_projective Y
  let (Y : D) : Epi (a.counit.app Y) := dom.epi_counit a Y
  have fmap (X : C) := fusionFPDim_map k F (fun A B => (Functor.Monoidal.μIso F A B).symm)
    (Functor.Monoidal.εIso F).symm X
  let d (j : SimpleClass D) := fusionFPDim k j.rep
  let err (j : SimpleClass D) := fusionFPDim k (U.obj j.rep) - d j
  have nonneg (j : SimpleClass D) : 0 ≤ err j :=
    sub_nonneg.mpr (fusionFPDim_le_adjoint_of_dominant k F dom a j.rep)
  have zero : ∑ j, d j * err j = 0 := by
    rw [fusionGlobalFPDim_adjoint_sum k a,
      fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass D))] at dim
    simpa only [err, mul_sub, Finset.sum_sub_distrib, d, ← sq, sub_eq_zero, Equiv.refl_apply] using dim
  have onSimple (j : SimpleClass D) : fusionFPDim k (U.obj j.rep) = d j := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg
      (fusionFPDim_rep_pos k i).le (nonneg i))).mp zero j (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (fusionFPDim_rep_pos k j).ne')
  let (Y : D) : IsIso (a.counit.app Y) := by
    apply isIso_of_epi_of_fusionFPDim k
    obtain ⟨n,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k Y
    change fusionFPDim k (F.obj (U.obj Y)) = fusionFPDim k Y
    rw [fmap, fusionFPDim_of_decomposition k (U.mapIso e ≪≫ U.mapBiproduct _),
      fusionFPDim_of_decomposition k e]
    exact Finset.sum_congr rfl fun j _ => onSimple (v j)
  let := faithful_of_fusionTensorFunctor k F
  let (X : C) : IsIso (a.unit.app X) := by
    let : IsIso (F.map (a.unit.app X)) := isIso_of_comp_hom_eq_id _ (a.left_triangle_components X)
    exact isIso_of_reflects_iso _ F
  exact a.toEquivalence.isEquivalence_functor

end CatLib
