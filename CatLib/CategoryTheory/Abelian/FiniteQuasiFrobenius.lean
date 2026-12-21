/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:39:52 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteOpposite
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator

/-! # One-sided quasi-Frobenius conditions in a finite abelian category

If all projectives are injective, the socles of indecomposable projective
covers exhaust the simple objects. Thus every object embeds into a projective
and every injective is projective. No splitting field is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteAbelianCategory
open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]

omit [Field k] [Linear k C] [FiniteAbelianCategory k C] in
private theorem hull_iso {S P I : C} [Simple S] [Injective P] (ind : Indecomposable P)
    (j : S ⟶ P) [Mono j] {i : S ⟶ I} (h : IsInjectiveHull i) : Nonempty (I ≅ P) := by
  let := h.injective
  let := h.mono
  obtain ⟨f,hf,_⟩ := h.factors j inferInstance inferInstance
  let g := Injective.factorThru (𝟙 I) f
  have e : f ≫ g = 𝟙 I := Injective.comp_factorThru _ _
  let : IsIso (f ≫ g) := by rw [e]; infer_instance
  have hn : ¬ IsZero I := fun z => Simple.not_isZero S (IsZero.of_mono_eq_zero i (z.eq_of_tgt _ _))
  let := isIso_of_retract_of_indecomposable ind hn f g
  exact ⟨asIso f⟩

variable (h : ∀ P : C, Projective P → Injective P)
include k h

/-- Every simple embeds into a projective cover, by counting simple classes. -/
theorem simple_mono_projective (X : C) [Simple X] :
    ∃ (P : C) (i : X ⟶ P), Projective P ∧ Mono i := by
  classical
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  choose P p c using fun i : SimpleClass C => exists_projective_cover k i.rep
  have ind (i : SimpleClass C) := (c i).indecomposable k
  let inj (i : SimpleClass C) := h (P i) (c i).projective
  choose S s m hm using fun i => (LocallyFinite.finite_length (k := k) _).exists_simple_mono (ind i).1
  let a (i : SimpleClass C) := SimpleClass.of (S i)
  have ha : Function.Injective a := by
    intro i j e
    obtain ⟨t⟩ := SimpleClass.of_eq_iff.mp e
    obtain ⟨I,q,hq⟩ := exists_injective_hull k (S i)
    obtain ⟨u⟩ := hull_iso (ind i) (m i) hq
    obtain ⟨v⟩ := hull_iso (ind j) (t.hom ≫ m j) hq
    let f := u.inv ≫ v.hom ≫ p j
    let := (c j).epi
    have : Epi f := by unfold f; infer_instance
    obtain ⟨g,eg⟩ := (c i).factors_to_simple k f
    have : Epi g := epi_of_epi_fac eg
    have nz : g ≠ 0 := fun z => Simple.not_isZero j.rep (IsZero.of_epi_eq_zero g z)
    let := (isIso_iff_nonzero g).mpr nz
    simpa using SimpleClass.of_eq_iff.mpr ⟨asIso g⟩
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective ha (SimpleClass.of X)
  obtain ⟨t⟩ := SimpleClass.of_eq_iff.mp hi
  exact ⟨P i,t.inv ≫ m i,(c i).projective,by infer_instance⟩

/-- Extend embeddings through the successive simple quotients. -/
theorem mono_projective (X : C) : ∃ (P : C) (i : X ⟶ P), Projective P ∧ Mono i := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero z => exact ⟨_,𝟙 _,z.projective,inferInstance⟩
  | snoc S ex simple _ ih =>
    obtain ⟨P,i,hp,hi⟩ := ih
    obtain ⟨Q,j,hq,hj⟩ := simple_mono_projective k h S.X₃
    let := h P hp
    let := ex.mono_f
    let t := Injective.factorThru i S.f
    have e : S.f ≫ t = i := Injective.comp_factorThru _ _
    have pr : Projective (P ⊞ Q) := by
      constructor
      intro A B f g _
      refine ⟨biprod.desc (Projective.factorThru (biprod.inl ≫ f) g)
        (Projective.factorThru (biprod.inr ≫ f) g),?_⟩
      ext <;> simp
    refine ⟨_,biprod.lift t (S.g ≫ j),pr,?_⟩
    apply Preadditive.mono_of_cancel_zero
    intro Y f hf
    have z : f ≫ S.g = 0 := (cancel_mono j).mp (by
      simpa using congrArg (· ≫ biprod.snd) hf)
    obtain ⟨b,rfl⟩ := ex.exact.lift' f z
    have bz : b ≫ i = 0 := by simpa [e] using congrArg (· ≫ biprod.fst) hf
    rw [show b = 0 from (cancel_mono i).mp (by simpa using bz),zero_comp]

theorem projective_of_injective (X : C) [Injective X] : Projective X := by
  obtain ⟨P,i,hp,hi⟩ := mono_projective k h X
  let r : Retract X P := ⟨i,Injective.factorThru (𝟙 X) i,Injective.comp_factorThru _ _⟩
  exact r.projective

end CatLib.FiniteAbelianCategory
