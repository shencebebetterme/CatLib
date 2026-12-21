/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:05:57 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CoverPermutation
public import CatLib.CategoryTheory.Abelian.EssentialImageCovers

/-! # Detecting essential surjectivity by a positive weight

A fully faithful right exact endofunctor of a finite abelian category
is an equivalence if it preserves a weight strictly decreasing on proper
quotients. We can use the length after applying a conservative exact functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
section Abelian
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [LocallyFinite k C] [Finite (SimpleClass C)]

include k in
/-- A fully faithful right exact endofunctor permuting simple classes is an
equivalence as soon as simple projective covers exist. -/
theorem SimpleProjectiveCovers.isEquivalence_of_permutation
    (P : SimpleProjectiveCovers C) (F : C ⥤ C) [F.Full] [F.Faithful]
    [PreservesFiniteColimits F] (σ : Equiv.Perm (SimpleClass C))
    (h : ∀ i : SimpleClass C, Nonempty (F.obj i.rep ≅ (σ i).rep)) : F.IsEquivalence := by
  have : F.EssSurj := by
    apply P.essSurj_of_mem_essImage k F
    intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact ⟨P.obj i, P.map_obj_iso k F σ h i⟩
  exact {}

end Abelian
end CatLib

namespace CatLib.FiniteEndofunctor
open CategoryTheory Limits Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] (F : C ⥤ C) [F.Full] [F.Faithful]
    (w : C → ℕ) (epi : ∀ {X Y : C} (p : X ⟶ Y) [Epi p], w Y ≤ w X ∧ (w Y = w X → IsIso p))
    (fixw : ∀ X, w (F.obj X) = w X)

omit [Abelian C] in
include epi in
theorem iso {X Y : C} (i : X ≅ Y) : w X = w Y :=
  le_antisymm (epi i.inv).1 (epi i.hom).1

variable [Finite (SimpleClass C)]

include epi fixw in
def perm (P : ℕ → Prop) (h : ∀ i : SimpleClass C, P (w i.rep) → Simple (F.obj i.rep)) :
    Equiv.Perm {i : SimpleClass C // P (w i.rep)} := by
  let f : {i : SimpleClass C // P (w i.rep)} → {i : SimpleClass C // P (w i.rep)} :=
    fun i => by
      have := h i.val i.property
      refine ⟨SimpleClass.of (F.obj i.val.rep),?_⟩
      rw [iso w epi (SimpleClass.repOfIso _),fixw]
      exact i.property
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro i j hij
  have := h i.val i.property
  have := h j.val j.property
  obtain ⟨a⟩ := SimpleClass.of_eq_iff.mp (show SimpleClass.of (F.obj i.val.rep) =
    SimpleClass.of (F.obj j.val.rep) from congrArg Subtype.val hij)
  apply Subtype.ext
  simpa using SimpleClass.of_eq_iff.mpr ⟨F.preimageIso a⟩

variable (k : Type*) [Field k] [Linear k C] [FiniteAbelianCategory k C]
    [PreservesFiniteColimits F]
include k epi fixw

theorem simple (i : SimpleClass C) : Simple (F.obj i.rep) := by
  suffices ∀ n, ∀ j : SimpleClass C, w j.rep = n → Simple (F.obj j.rep) from this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    have small (a : SimpleClass C) (ha : w a.rep < n) : Simple (F.obj a.rep) :=
      ih _ ha a rfl
    have nz : ¬ IsZero (F.obj j.rep) := by
      intro z
      exact id_nonzero j.rep (F.map_injective (by rw [F.map_id,F.map_zero]; exact z.eq_zero_of_src _))
    obtain ⟨l,p,hp⟩ := (LocallyFinite.finite_length (k := k) _).exists_epi_simple nz
    by_cases h : w l.rep = w (F.obj j.rep)
    · let := (epi p).2 h
      exact Simple.of_iso (asIso p)
    have lt : w l.rep < n := by
      rw [← hj,← fixw j.rep]
      exact lt_of_le_of_ne (epi p).1 h
    let σ := perm F w epi fixw (· < n) small
    obtain ⟨a,ha⟩ := σ.surjective ⟨l,lt⟩
    have := small a.val a.property
    have e : SimpleClass.of (F.obj a.val.rep) = l := congrArg Subtype.val ha
    obtain ⟨s⟩ := SimpleClass.of_eq_iff.mp (e.trans (SimpleClass.of_rep l).symm)
    let g := F.preimage (p ≫ s.inv)
    have gne : g ≠ 0 := by
      intro he
      have hg := F.map_preimage (p ≫ s.inv)
      change F.map g = _ at hg
      rw [he,F.map_zero] at hg
      exact Simple.not_isZero _ (IsZero.of_epi_eq_zero _ hg.symm)
    let := isIso_of_hom_simple gne
    exact (a.property.ne ((iso w epi (asIso g).symm).trans hj)).elim

theorem equivalence : F.IsEquivalence := by
  let e := Equiv.subtypeUnivEquiv (fun _ : SimpleClass C => trivial)
  let d := perm F w epi fixw (fun _ => True) (fun i _ => simple F w epi fixw k i)
  apply (SimpleProjectiveCovers.choose k C).isEquivalence_of_permutation k F ((e.symm.trans d).trans e)
  intro i
  have := simple F w epi fixw k i
  exact ⟨(SimpleClass.repOfIso (F.obj i.rep)).symm⟩

end CatLib.FiniteEndofunctor

namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

theorem ObjectCompositionSeries.map_equivalence (E : C ⥤ D) [E.IsEquivalence]
    {X : C} (s : ObjectCompositionSeries X) :
    ∃ t : ObjectCompositionSeries (E.obj X), t.length = s.length := by
  induction s with
  | zero z => exact ⟨.zero (E.map_isZero z),rfl⟩
  | snoc S h a _ ih =>
    obtain ⟨t,ht⟩ := ih
    let := h.mono_f
    let := h.epi_g
    let : Mono (E.map S.f) := E.map_mono _
    let : Epi (E.map S.g) := E.map_epi _
    refine ⟨.snoc (S.map E) (h.map E) (simple_obj E _) t,?_⟩
    simp [ObjectCompositionSeries.length,ObjectCompositionSeries.factors] at ht ⊢
    exact ht

/-- The conservative functor need only preserve epis. The comparison with
an autoequivalence in the target can be pointwise. -/
theorem FiniteEndofunctor.of_comparison (k : Type*) [Field k] [Linear k C]
    [FiniteAbelianCategory k C] (F : C ⥤ C) [F.Full] [F.Faithful] [PreservesFiniteColimits F]
    (U : C ⥤ D) [U.ReflectsIsomorphisms] [U.PreservesEpimorphisms]
    (fin : ∀ X : D, HasFiniteLength X) (E : D ⥤ D) [E.IsEquivalence]
    (h : ∀ X, Nonempty (U.obj (F.obj X) ≅ E.obj (U.obj X))) : F.IsEquivalence := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let s (X : D) := (fin X).some
  apply equivalence F (fun X => (s (U.obj X)).length) _ _ k
  · intro X Y p _
    obtain ⟨a,b⟩ := ObjectCompositionSeries.length_epi (U.map p) (s _) (s _)
    exact ⟨a,fun w => by let := b w; exact isIso_of_reflects_iso p U⟩
  · intro X
    obtain ⟨i⟩ := h X
    obtain ⟨t,ht⟩ := (s (U.obj X)).map_equivalence E
    exact (le_antisymm (ObjectCompositionSeries.length_epi i.inv t (s _)).1
      (ObjectCompositionSeries.length_epi i.hom (s _) t).1).trans ht

end CatLib
