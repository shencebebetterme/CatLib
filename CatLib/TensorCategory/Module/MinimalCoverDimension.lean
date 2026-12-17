/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:40:19 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveCoverSums
public import CatLib.TensorCategory.Distinguished.Dimension
public import CatLib.TensorCategory.Equivariantization.FPDim

/-! # Minimizing the dimension of a projective cover

For an additive functor from a finite tensor category, consider projective
presentations of its values on nonzero projective objects. The dimension of
the presenting projective, divided by the dimension of the argument, has
a minimum. It suffices to test on the finitely many indecomposable projectives.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C]
  [FiniteTensorCategory k C] [Category* M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]

namespace FiniteTensorCategory

theorem fpDim_biproduct {J : Type*} [Fintype J] (V : J → C) :
    fpDim k (⨁ V) = ∑ i, fpDim k (V i) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  simp only [fpDim_eq_dimensionCharacter, of_biproduct, map_sum]

theorem fpDim_of_nonzero {X : C} (nz : ¬ IsZero X) : 0 < fpDim k X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fpDim_eq_dimensionCharacter]
  exact fpDim_of_pos k X nz

theorem fpDim_le_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] : fpDim k Y ≤ fpDim k X := by
  have seq : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have h := fpDim_shortExact k _ seq
  change fpDim k X = fpDim k (kernel f) + fpDim k Y at h
  rw [h]
  apply le_add_of_nonneg_left
  by_cases z : IsZero (kernel f)
  · exact ((fpDim_eq_zero_iff k _).mpr z).symm.le
  · exact (fpDim_of_nonzero k z).le

end FiniteTensorCategory
open FiniteTensorCategory
variable (U : M ⥤ C) [U.PreservesEpimorphisms]

omit [Abelian M] [Linear k M] [FiniteAbelianCategory k M] in
/-- A projective cover is no larger than any other projective mapping onto the same object. -/
theorem IsProjectiveCover.fpDim_le {P X Q : M} {p : P ⟶ X} (hp : IsProjectiveCover p)
    (q : Q ⟶ X) [Projective Q] [Epi q] : fpDim k (U.obj P) ≤ fpDim k (U.obj Q) := by
  obtain ⟨f, _, _⟩ := hp.factors q inferInstance inferInstance
  exact fpDim_le_of_epi k (U.map f)

/-- For a conservative functor, equality with the least dimension forces a cover. -/
theorem isProjectiveCover_of_fpDim_le [U.ReflectsIsomorphisms] {P X : M}
    (p : P ⟶ X) [Projective P] [Epi p]
    (min : ∀ {Q : M} (q : Q ⟶ X) [Projective Q] [Epi q],
      fpDim k (U.obj P) ≤ fpDim k (U.obj Q)) : IsProjectiveCover p := by
  obtain ⟨Q,q,hq⟩ := FiniteAbelianCategory.exists_projective_cover k X
  have := hq.epi
  have := hq.projective
  obtain ⟨f, ef, eq⟩ := hq.factors p inferInstance inferInstance
  have := isIso_of_epi_of_fpDim_eq k (U.map f) (le_antisymm (min q) (hq.fpDim_le k U p))
  have := isIso_of_reflects_iso f U
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro R r proj ep
  obtain ⟨g, eg, egq⟩ := hq.factors r proj ep
  exact ⟨g ≫ inv f, inferInstance, by simp [← eq, egq]⟩

/-- Mathlib's finite biproduct preservation class uses small indexing types.
Here the finite type of summands can live in an arbitrary universe. -/
theorem preservesLargeFiniteBiproduct {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive] {J : Type*} [Fintype J]
    (V : J → A) : PreservesBiproduct V F := by
  refine ⟨fun hb => ⟨isBilimitOfTotal _ ?_⟩⟩
  simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
  erw [← F.map_sum, ← F.map_id, IsBilimit.total hb]

set_option maxHeartbeats 800000 in
/-- The smallest ratio of dimensions is attained on a cover of an indecomposable
projective's image. This gives a lower bound even for decomposable arguments. -/
theorem exists_minimal_projective_ratio [U.Additive] (F : C ⥤ M) [F.Additive] :
    ∃ (P : C) (Q : M) (q : Q ⟶ F.obj P), Projective P ∧ ¬ IsZero P ∧
      IsProjectiveCover q ∧ ∀ (R : C) [Projective R] {S : M} (s : S ⟶ F.obj R)
        [Projective S] [Epi s],
        fpDim k (U.obj Q) / fpDim k P * fpDim k R ≤ fpDim k (U.obj S) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := RingCategory.simpleUnit (C := C) k
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  let P := SimpleProjectiveCovers.choose k C
  choose Q q hq using fun i => FiniteAbelianCategory.exists_projective_cover k (F.obj (P.obj i))
  have nz (i : SimpleClass C) : ¬ IsZero (P.obj i) := by
    have := (P.isCover i).epi
    exact fun z => Simple.not_isZero _ (IsZero.of_epi_eq_zero (P.π i) (z.eq_zero_of_src _))
  let ratio (i : SimpleClass C) := fpDim k (U.obj (Q i)) / fpDim k (P.obj i)
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  refine ⟨P.obj i, Q i, q i, (P.isCover i).projective, nz i, hq i, ?_⟩
  intro R hR S s hS es
  let J := (j : SimpleClass C) × Fin (Module.finrank k (R ⟶ j.rep))
  let V (a : J) := P.obj a.1
  let W (a : J) := Q a.1
  let e : R ≅ ⨁ V := P.decomposition k (split_of_isAlgClosed C k) R
  have := preservesLargeFiniteBiproduct F V
  have := preservesLargeFiniteBiproduct U W
  let d : F.obj R ≅ ⨁ (F.obj ∘ V) := F.mapIso e ≪≫ F.mapBiproduct V
  let t : ∀ a : J, W a ⟶ (F.obj ∘ V) a := fun a => q a.1
  have hc : IsProjectiveCover (biproduct.map t) :=
    IsProjectiveCover.biproduct_map k (fun a => hq a.1)
  refine le_trans ?_ (hc.fpDim_le k U (s ≫ d.hom))
  rw [fpDim_iso k e, fpDim_iso k (U.mapBiproduct W), fpDim_biproduct, fpDim_biproduct,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (le_div_iff₀ (fpDim_of_nonzero k (nz a.1))).mp (least a.1 (Finset.mem_univ _))

end CatLib
