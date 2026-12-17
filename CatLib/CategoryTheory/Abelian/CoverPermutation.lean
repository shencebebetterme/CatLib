/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:04:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveDecomposition
public import CatLib.CategoryTheory.Abelian.Fitting

/-!
# Permuting projective covers (EGNO 4.2.10)

If a full functor hits all simples by images of simples, the image of a
projective cover still has essential projection to its top. Thus the cover
of the image simple surjects onto the image of its cover. For an endofunctor
we compare lengths simultaneously over the finite set of simple classes.
This requires preservation of epimorphisms and reflection of isomorphisms,
without any assumption about the preservation of length.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C]

/-- An epimorphism cannot increase length. Equality forces the kernel to vanish. -/
theorem ObjectCompositionSeries.length_epi {X Y : C} (p : X ⟶ Y) [Epi p]
    (s : ObjectCompositionSeries X) (t : ObjectCompositionSeries Y) :
    t.length ≤ s.length ∧ (t.length = s.length → IsIso p) := by
  have ex : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  obtain ⟨u⟩ := HasFiniteLength.of_mono ⟨s⟩ (kernel.ι p)
  have len : s.length = u.length + t.length :=
    (congrArg Multiset.card (factors_add ex u s t)).trans (Multiset.card_add _ _)
  refine ⟨by omega, fun e => ex.isIso_g_iff.mpr ?_⟩
  apply u.isZero_of_factors_eq_zero
  exact Multiset.card_eq_zero.mp (show u.length = 0 by omega)

/-- A finite family of epimorphisms from a permuted family onto its image
under a conservative endofunctor preserving epis consists of isomorphisms.

Minimize the total length of the family after applying such an endofunctor
`T`. Applying `T` to the epimorphisms cannot decrease that sum, since `F ⋙ T`
is a competitor. Consequently each individual epimorphism preserves length. -/
theorem isIso_of_epi_permutation (finite : ∀ X : C, HasFiniteLength X)
    (F : C ⥤ C) [F.ReflectsIsomorphisms] [F.PreservesEpimorphisms]
    {ι : Type*} [Finite ι] (X : ι → C) (σ : Equiv.Perm ι)
    (p : ∀ i, X (σ i) ⟶ F.obj (X i)) [∀ i, Epi (p i)] (i : ι) : IsIso (p i) := by
  let := Fintype.ofFinite ι
  let s (Y : C) := (finite Y).some
  let total (T : C ⥤ C) := ∑ j, (s (T.obj (X j))).length
  let admissible (n : ℕ) := ∃ T : C ⥤ C, T.ReflectsIsomorphisms ∧
    T.PreservesEpimorphisms ∧ total T = n
  have ex : ∃ n, admissible n := ⟨_, 𝟭 C, inferInstance, inferInstance, rfl⟩
  obtain ⟨T, hT, epi, hmin⟩ := Nat.find_spec ex
  have le : total T ≤ total (F ⋙ T) := hmin.le.trans
    (Nat.find_min' ex ⟨F ⋙ T, inferInstance, inferInstance, rfl⟩)
  have val (j : ι) := ObjectCompositionSeries.length_epi (T.map (p j))
    (s (T.obj (X (σ j)))) (s (T.obj (F.obj (X j))))
  have eq : (∑ j, (s (T.obj (F.obj (X j)))).length) =
      ∑ j, (s (T.obj (X (σ j)))).length := by
    refine le_antisymm (Finset.sum_le_sum fun j _ => (val j).1) ?_
    rw [Equiv.sum_comp σ (fun j => (s (T.obj (X j))).length)]
    exact le
  have := (val i).2 ((Finset.sum_eq_sum_iff_of_le (fun j _ => (val j).1)).mp eq i
    (Finset.mem_univ _))
  exact isIso_of_reflects_iso (p i) T

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]

include k in
/-- If all simple targets are images of simples under a full functor, every
lift through an image cover which surjects onto the top is already epic.
The functor is not required to preserve projectives. -/
theorem epi_of_lift_cover {D : Type*} [Category* D] [Abelian D] [Linear k D] [LocallyFinite k D]
    (F : C ⥤ D) [F.Full]
    (simples : ∀ j : SimpleClass D, ∃ i : SimpleClass C, Nonempty (F.obj i.rep ≅ j.rep))
    {P S : C} [Simple S] {p : P ⟶ S} (hp : IsProjectiveCover p)
    {T : D} (b : T ⟶ F.obj P) [Epi (b ≫ F.map p)] : Epi b := by
  apply epi_of_injective_precomp_simple b (LocallyFinite.finite_length (k := k) _)
  intro j u v h
  obtain ⟨i, ⟨e⟩⟩ := simples j
  have factor (g : F.obj P ⟶ j.rep) : ∃ a : F.obj S ⟶ j.rep, F.map p ≫ a = g := by
    obtain ⟨a, ha⟩ := (hp.homToSimpleEquiv k i.rep).surjective (F.preimage (g ≫ e.inv))
    change p ≫ a = _ at ha
    refine ⟨F.map a ≫ e.hom, ?_⟩
    rw [← F.map_comp_assoc, ha, F.map_preimage, Category.assoc, e.inv_hom_id, Category.comp_id]
  obtain ⟨a, rfl⟩ := factor u
  obtain ⟨a', rfl⟩ := factor v
  have eq : a = a' := (cancel_epi (b ≫ F.map p)).mp (by simpa only [Category.assoc] using h)
  rw [eq]

namespace SimpleProjectiveCovers

variable (P : SimpleProjectiveCovers C) (F : C ⥤ C) [F.Full] [F.PreservesEpimorphisms]
    (σ : Equiv.Perm (SimpleClass C))
    (h : ∀ i : SimpleClass C, Nonempty (F.obj i.rep ≅ (σ i).rep))

include k h in
/-- The cover of the image simple surjects onto the image of the cover. -/
theorem exists_epi_map_obj (i : SimpleClass C) :
    ∃ p : P.obj (σ i) ⟶ F.obj (P.obj i), Epi p := by
  obtain ⟨e⟩ := h i
  have := (P.isCover i).epi
  have := (P.isCover (σ i)).epi
  obtain ⟨p, hp⟩ := Projective.factors (P.π (σ i) ≫ e.inv) (F.map (P.π i))
  have : Epi (p ≫ F.map (P.π i)) := by rw [hp]; infer_instance
  refine ⟨p, epi_of_lift_cover k F ?_ (P.isCover i) p⟩
  intro j
  obtain ⟨l, rfl⟩ := σ.surjective j
  exact ⟨l, h l⟩

include k h in
/-- EGNO 4.2.10. A fully faithful endofunctor preserving epimorphisms
and permuting the finitely many simple classes permutes their projective
covers in exactly the same way. -/
theorem map_obj_iso [F.Faithful] [Finite (SimpleClass C)] (i : SimpleClass C) :
    Nonempty (F.obj (P.obj i) ≅ P.obj (σ i)) := by
  choose p hp using P.exists_epi_map_obj k F σ h
  have := isIso_of_epi_permutation (LocallyFinite.finite_length (k := k)) F P.obj σ p i
  exact ⟨(asIso (p i)).symm⟩

end SimpleProjectiveCovers

end CatLib
