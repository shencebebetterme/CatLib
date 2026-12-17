/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws

/-! # Composition length of a finite direct sum of simples -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CatLib

variable {C : Type*} [Category* C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite semisimple decomposition of `X` yields a composition series by adjoining
its simple summands one at a time. -/
theorem IsFiniteSemisimple.hasFiniteLength {X : C} (hX : IsFiniteSemisimple X) :
    HasFiniteLength X := by
  classical
  obtain ⟨n, V, hs, ⟨e⟩⟩ := hX
  induction n generalizing X with
  | zero =>
    have h : 𝟙 (⨁ V) = 0 := biproduct.hom_ext _ _ (fun j ↦ Fin.elim0 j)
    exact ⟨.zero ((IsZero.iff_id_eq_zero _).2 (by
      simpa using congrArg (fun f ↦ e.hom ≫ f ≫ e.inv) h))⟩
  | succ n ih =>
    let W (j : Fin n) := V j.succ
    let i : ⨁ W ⟶ X := biproduct.desc (fun j ↦ biproduct.ι V j.succ) ≫ e.inv
    let p : X ⟶ V 0 := e.hom ≫ biproduct.π V 0
    let S := ShortComplex.mk i p (by
      apply biproduct.hom_ext'
      intro j
      simp [i, p])
    let tailProjection : ⨁ V ⟶ ⨁ W := biproduct.lift fun j ↦ biproduct.π V j.succ
    have head : biproduct.ι V 0 ≫ tailProjection = 0 := by
      apply biproduct.hom_ext
      intro l
      simp [tailProjection, W, biproduct.ι_π_ne V (Fin.succ_ne_zero l).symm]
    have tail (j : Fin n) : biproduct.ι V j.succ ≫ tailProjection = biproduct.ι W j := by
      apply biproduct.hom_ext
      intro l
      by_cases h : j = l
      · subst l
        simp [tailProjection, W]
      · simp [tailProjection, W, h]
    let split : S.Splitting :=
      { r := e.hom ≫ tailProjection
        s := biproduct.ι V 0 ≫ e.inv
        f_r := by
          apply biproduct.hom_ext'
          intro j
          apply biproduct.hom_ext
          intro l
          by_cases h : j = l
          · subst l
            simp [S, i, tailProjection, W]
          · simp [S, i, tailProjection, W, h]
        s_g := by simp [S, p]
        id := by
          apply (cancel_epi e.inv).1
          apply biproduct.hom_ext'
          intro j
          induction j using Fin.cases with
          | zero => simp [S, i, p, Preadditive.comp_add, Category.assoc, reassoc_of% head]
          | succ j => simp [S, i, p, Preadditive.comp_add, Category.assoc, reassoc_of% tail j] }
    obtain ⟨series⟩ := ih W (fun j ↦ hs j.succ) (Iso.refl (⨁ W))
    exact ⟨.snoc S split.shortExact (hs 0) series⟩

section

open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category* A] [Abelian A]

private def appendSimpleIso {n : ℕ} (v : Fin n → A) (S : A) :
    (⨁ v) ⊞ S ≅ ⨁ (Fin.cases S v) := by
  let w (i : Fin (n+1)) : A := Fin.cases S v i
  let j₁ : ⨁ v ⟶ ⨁ w := biproduct.desc (fun i => biproduct.ι w i.succ)
  let q : (i : Fin (n+1)) → w i ⟶ (⨁ v) ⊞ S :=
    Fin.cases biprod.inr (fun i => biproduct.ι v i ≫ biprod.inl)
  refine ⟨biprod.desc j₁ (biproduct.ι w 0), biproduct.desc q, ?_, ?_⟩
  · apply biprod.hom_ext'
    · apply biproduct.hom_ext'
      intro i
      simp [j₁, q, ← Category.assoc]
    · simp [q]; rfl
  · apply biproduct.hom_ext'
    intro i
    induction i using Fin.cases with
    | zero => simp [q]; rfl
    | succ i => simp [q, j₁]; rfl

/-- A finite composition series with split short exact sequences gives a direct sum of simples. -/
theorem semisimple_of_split_sequences
    (split : ∀ (S : ShortComplex A), S.ShortExact → Simple S.X₃ → Nonempty S.Splitting) {X : A} (h : HasFiniteLength X) :
    IsFiniteSemisimple X := by
  obtain ⟨s⟩ := h
  induction s with
  | zero h =>
    let v : Fin 0 → A := Fin.elim0
    exact ⟨0, v, fun i => i.elim0, ⟨h.iso (by
      rw [IsZero.iff_id_eq_zero]
      apply biproduct.hom_ext
      intro i
      exact i.elim0)⟩⟩
  | snoc K hK hS _ ih =>
    obtain ⟨n, v, hv, ⟨e⟩⟩ := ih
    obtain ⟨sp⟩ := split K hK hS
    exact ⟨n + 1, Fin.cases K.X₃ v, Fin.cases hS hv,
      ⟨sp.isoBinaryBiproduct ≪≫ biprod.mapIso e (Iso.refl _) ≪≫ appendSimpleIso v K.X₃⟩⟩

end

end CatLib
