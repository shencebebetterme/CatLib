/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:55:07 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Filtrations
public import CatLib.CategoryTheory.Semisimple.Closure

/-!
# Semisimplicity and the first two coradical stages (EGNO 1.13.5)

A nonsplit extension of a simple object by a semisimple object has the kernel
as its socle. Its second socle layer is the whole object, so it witnesses
strict inclusion of the first two stages. Induction on a composition series
then proves the criterion without using a linear structure or enough projectives.
-/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {A X : C}

/-- A semisimple subobject containing every simple subobject is the socle. -/
theorem IsFiniteSemisimple.isSocle_mk (hA : IsFiniteSemisimple A) (i : A ⟶ X) [Mono i]
    (upper : ∀ T : Subobject X, Simple (T : C) → T ≤ Subobject.mk i) :
    IsSocle (Subobject.mk i) := by
  refine ⟨fun T hT => upper T hT, ?_⟩
  intro W hW
  obtain ⟨n, V, hV, ⟨e⟩⟩ := hA
  let j (a : Fin n) := biproduct.ι V a ≫ e.inv ≫ i
  have le (a : Fin n) : Subobject.mk (j a) ≤ W :=
    hW (show Simple (Subobject.mk (j a) : C) from Simple.of_iso (Subobject.underlyingIso (j a)))
  let l (a : Fin n) := Subobject.ofMkLE (j a) W (le a)
  refine Subobject.mk_le_of_comm (e.hom ≫ biproduct.desc l) ?_
  apply (cancel_epi e.inv).1
  apply biproduct.hom_ext'
  intro a
  simp [l, j]

/-- A finite sum of simple objects is its own socle. -/
theorem IsFiniteSemisimple.isSocle_top (h : IsFiniteSemisimple X) :
    IsSocle (⊤ : Subobject X) := by
  rw [Subobject.top_eq_id]
  exact h.isSocle_mk _ (fun _ _ => by rw [← Subobject.top_eq_id]; exact le_top)

/-- A semisimple subobject that contains the simple subobjects is exactly
the first socle layer, accounting for the initial quotient by zero. -/
theorem IsFiniteSemisimple.isSocleLayer_one (hA : IsFiniteSemisimple A) (i : A ⟶ X) [Mono i]
    (upper : ∀ T : Subobject X, Simple (T : C) → T ≤ Subobject.mk i) :
    IsSocleLayer X 1 (Subobject.mk i) := by
  let p := cokernel.π (⊥ : Subobject X).arrow
  have : IsIso p := by
    dsimp [p]
    rw [Subobject.bot_arrow]
    infer_instance
  have h : IsSocle ((Subobject.map p).obj (Subobject.mk i)) := by
    rw [Subobject.map_mk]
    apply hA.isSocle_mk
    intro T hT
    have ht := upper (Subobject.mk (T.arrow ≫ inv p))
      (Simple.of_iso (Subobject.underlyingIso (T.arrow ≫ inv p)))
    refine Subobject.le_mk_of_comm (Subobject.ofMkLEMk _ _ ht) ?_
    rw [← Category.assoc, Subobject.ofMkLEMk_comp]
    simp
  have first := IsSocleLayer.succ (IsSocleLayer.zero (X := X)) _ h
  rwa [Subobject.pullback_map_self p] at first

/-- A semisimple object belongs to the zeroth coradical stage. -/
theorem IsFiniteSemisimple.mem_coradical_zero (h : IsFiniteSemisimple X) :
    coradicalFiltration C 0 X := by
  refine ⟨1, le_rfl, ?_⟩
  rw [Subobject.top_eq_id]
  exact h.isSocleLayer_one _ (fun _ _ => by rw [← Subobject.top_eq_id]; exact le_top)

/-- The first layer of an object in the zeroth coradical stage is the whole
object. This also covers the case when the zero layer already suffices. -/
theorem IsSocleLayer.eq_top_of_mem_coradical_zero {T : Subobject X}
    (first : IsSocleLayer X 1 T) (h : coradicalFiltration C 0 X) : T = ⊤ := by
  obtain ⟨n, hn, layer⟩ := h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact top_unique ((layer.unique (IsSocleLayer.zero (X := X))).le.trans bot_le)
  · exact first.unique layer

/-- A nonsplit extension of a simple quotient by a semisimple kernel lies
in the first coradical stage and outside the zeroth. -/
theorem coradical_of_nonsplit_extension (S : ShortComplex C) (hs : S.ShortExact)
    (hA : IsFiniteSemisimple S.X₁) [Simple S.X₃] (ns : ¬ IsSplitEpi S.g) :
    coradicalFiltration C 1 S.X₂ ∧ ¬ coradicalFiltration C 0 S.X₂ := by
  let := hs.mono_f
  let := hs.epi_g
  have first : IsSocleLayer S.X₂ 1 (Subobject.mk S.f) := by
    apply hA.isSocleLayer_one
    intro T hT
    have z : T.arrow ≫ S.g = 0 := by
      by_contra nz
      let := isIso_of_hom_simple nz
      exact ns (IsSplitEpi.mk' ⟨inv (T.arrow ≫ S.g) ≫ T.arrow, by simp⟩)
    exact Subobject.le_mk_of_comm (hs.exact.lift T.arrow z) (hs.exact.lift_f T.arrow z)
  constructor
  · let e : cokernel (Subobject.mk S.f).arrow ≅ S.X₃ :=
      cokernel.mapIso _ S.f (Subobject.underlyingIso S.f) (Iso.refl _) (by simp) ≪≫
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel S.f) hs.exact.gIsCokernel
    let := Simple.of_iso e
    have second := first.succ ⊤ (IsFiniteSemisimple.of_simple _).isSocle_top
    rw [Subobject.pullback_top] at second
    exact ⟨2, le_rfl, second⟩
  · intro h
    have : IsIso S.f := (Subobject.isIso_iff_mk_eq_top _).2
      (first.eq_top_of_mem_coradical_zero h)
    have z : S.g = 0 := (cancel_epi S.f).1 (by simp)
    exact id_nonzero S.X₃ ((cancel_epi S.g).1 (by simp [z]))

/-- Equality of the two stages splits extensions of simples by semisimple
objects. No ambient finite-length hypothesis is needed for this step. -/
theorem splitEpi_of_coradical_eq (h : coradicalFiltration C 0 = coradicalFiltration C 1)
    (S : ShortComplex C) (hs : S.ShortExact) (hA : IsFiniteSemisimple S.X₁) [Simple S.X₃] :
    IsSplitEpi S.g := by
  by_contra ns
  obtain ⟨h₁, h₀⟩ := coradical_of_nonsplit_extension S hs hA ns
  exact h₀ (h.symm ▸ h₁)

/-- If the first two coradical stages agree, every finite-length object
is a finite direct sum of simples. -/
theorem HasFiniteLength.semisimple_of_coradical_eq (finite : HasFiniteLength X)
    (h : coradicalFiltration C 0 = coradicalFiltration C 1) : IsFiniteSemisimple X := by
  obtain ⟨series⟩ := finite
  induction series with
  | zero z =>
    let V : Fin 0 → C := Fin.elim0
    have zero : IsZero (⨁ V) := by
      rw [IsZero.iff_id_eq_zero]
      exact biproduct.hom_ext _ _ fun i => i.elim0
    exact (IsFiniteSemisimple.of_simples V fun i => i.elim0).of_iso (z.iso zero)
  | snoc S hs simple _ ih =>
    let := splitEpi_of_coradical_eq h S hs ih
    let s := ShortComplex.Splitting.ofExactOfSection S hs.exact
      (section_ S.g) (IsSplitEpi.id S.g) hs.mono_f
    exact (ih.biprod (IsFiniteSemisimple.of_simple S.X₃)).of_iso s.isoBinaryBiproduct

/-- EGNO Proposition 1.13.5 for an arbitrary abelian length category. -/
theorem semisimple_iff_coradical_eq (finite : ∀ X : C, HasFiniteLength X) :
    (∀ X : C, IsFiniteSemisimple X) ↔ coradicalFiltration C 0 = coradicalFiltration C 1 := by
  constructor
  · intro h
    exact le_antisymm (coradicalFiltration_mono C (Nat.zero_le 1))
      (fun X _ => (h X).mem_coradical_zero)
  · exact fun h X => (finite X).semisimple_of_coradical_eq h

/-- EGNO Proposition 1.13.5, categorical part, in the locally finite setting. -/
theorem LocallyFinite.semisimple_iff_coradical_eq (k : Type*) [Field k] (C : Type*)
    [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C] :
    (∀ X : C, IsFiniteSemisimple X) ↔ coradicalFiltration C 0 = coradicalFiltration C 1 :=
  CatLib.semisimple_iff_coradical_eq (LocallyFinite.finite_length k)

end CatLib
