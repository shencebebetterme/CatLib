/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws
public import Mathlib.CategoryTheory.Generator.Preadditive

/-! # A projective generator for a finite abelian category (§1.8) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits

attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C]

/-- The first nonzero stage of a composition series is simple. -/
theorem HasFiniteLength.exists_simple_mono {Y : C} (finite : HasFiniteLength Y) (nz : ¬ IsZero Y) :
    ∃ (X : C) (_ : Simple X) (i : X ⟶ Y), Mono i := by
  obtain ⟨series⟩ := finite
  induction series with
  | zero z => exact (nz z).elim
  | snoc S hs hsimple _ ih =>
    by_cases h : IsZero S.X₁
    · let := hs.epi_g
      let := hs.exact.mono_g (h.eq_zero_of_src _)
      let := isIso_of_mono_of_epi S.g
      exact ⟨S.X₃, hsimple, inv S.g, inferInstance⟩
    · obtain ⟨X, s, i, hi⟩ := ih h
      let := hs.mono_f
      exact ⟨X, s, i ≫ S.f, mono_comp _ _⟩

variable (k : Type*) [Field k] [Linear k C]

include k in
/-- A finite direct sum of projectives presenting the simple representatives is
a projective separator. Every nonzero image admits a map from one summand. -/
theorem LocallyFinite.exists_projective_separator [LocallyFinite k C] [EnoughProjectives C]
    [Finite (SimpleClass C)] : ∃ P : C, Projective P ∧ IsSeparator P := by
  classical
  let := Fintype.ofFinite (SimpleClass C)
  let V (i : SimpleClass C) := Projective.over i.rep
  let P := ⨁ V
  have projective : Projective P := by
    constructor
    intro A B t f epi
    refine ⟨biproduct.desc (fun i => Projective.factorThru (biproduct.ι V i ≫ t) f), ?_⟩
    apply biproduct.hom_ext'
    intro i
    simp
  refine ⟨P, projective, (Preadditive.isSeparator_iff P).2 ?_⟩
  intro X Y f vanish
  by_contra nz
  have nzI : ¬ IsZero (Abelian.image f) := fun z => nz (by
    rw [← Abelian.image.fac f, z.eq_zero_of_src (Abelian.image.ι f), comp_zero])
  obtain ⟨S, s, i, mono⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono nzI
  let j := SimpleClass.of S
  let q := biproduct.π V j ≫ Projective.π j.rep ≫ (SimpleClass.repOfIso S).hom
  have epi : Epi q := by dsimp [q]; infer_instance
  let a := Projective.factorThru (q ≫ i) (Abelian.factorThruImage f)
  have e := vanish a
  rw [← Abelian.image.fac f, ← Category.assoc, show a ≫ Abelian.factorThruImage f = q ≫ i from
    Projective.factorThru_comp _ _, Category.assoc] at e
  have z : i ≫ Abelian.image.ι f = 0 := (cancel_epi q).1 (by simpa using e)
  have zi : i = 0 := (cancel_mono (Abelian.image.ι f)).1 (by simpa using z)
  exact id_nonzero S ((cancel_mono i).1 (by simp [zi]))

include k in
/-- Finite abelian categories have a projective generator. -/
theorem FiniteAbelianCategory.exists_projective_separator [FiniteAbelianCategory k C] :
    ∃ P : C, Projective P ∧ IsSeparator P := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact LocallyFinite.exists_projective_separator k

end CatLib
