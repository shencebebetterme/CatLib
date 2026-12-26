/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean
  Copyright (c) 2023 Johan Commelin. Authors: Johan Commelin, Joël Riou
-/
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import CatLib.HigherCategory.Nerve
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
/-! # Nerves of isofibrations of groupoids -/

universe v u

open CategoryTheory Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory
  CartesianMonoidalCategory Opposite

namespace HigherCat

/-- A map of simplicial sets is a Kan fibration as soon as every compatible family of faces of
a horn, lying over the faces of a simplex of the target, is the family of faces of a simplex
lying over that simplex. -/
theorem fibration_of_forall_exists_lift {X Y : SSet.{u}} (p : X ⟶ Y)
    (h : ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X)
      (_ : SSet.horn.IsCompatible f) (b : Δ[n + 1] ⟶ Y)
      (_ : ∀ (j : Fin (n + 2)) (hj : j ≠ i), f j hj ≫ p = SSet.stdSimplex.δ j ≫ b),
      ∃ φ : Δ[n + 1] ⟶ X,
        (∀ (j : Fin (n + 2)) (hj : j ≠ i), SSet.stdSimplex.δ j ≫ φ = f j hj) ∧ φ ≫ p = b) :
    Fibration p := by
  rw [HomotopicalAlgebra.fibration_iff, fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := h _ (SSet.horn.IsCompatible.of_hom t) b (fun j hj => by
    rw [Category.assoc, sq.w, SSet.horn.ι_ι_assoc])
  exact ⟨⟨{ l := φ
            fac_left := SSet.horn.hom_ext' (by simpa using hφ)
            fac_right := hφ' }⟩⟩

section Groupoid

variable {G : Type u} [Groupoid.{v} G]

/-- A chain of at least two composable arrows in a groupoid is determined by its faces other
than the `i`-th one: every vertex is joined to the vertex `i` inside one of these faces. -/
theorem chain_ext_of_faces {m : ℕ} (i : Fin (m + 3)) {y y' : Fin (m + 3) ⥤ G}
    (h : ∀ j : Fin (m + 3), j ≠ i → cofaceFunctor j ⋙ y = cofaceFunctor j ⋙ y') : y = y' := by
  have hface : ∀ p : Fin (m + 3), ∃ (j : Fin (m + 3)) (_ : j ≠ i) (b p' : Fin (m + 2)),
      j.succAbove b = i ∧ j.succAbove p' = p := by
    intro p
    obtain ⟨j, hji, hjp⟩ : ∃ j : Fin (m + 3), j ≠ i ∧ j ≠ p := by
      by_cases h0 : (⟨0, by omega⟩ : Fin (m + 3)) ≠ i ∧ (⟨0, by omega⟩ : Fin (m + 3)) ≠ p
      · exact ⟨_, h0⟩
      by_cases h1 : (⟨1, by omega⟩ : Fin (m + 3)) ≠ i ∧ (⟨1, by omega⟩ : Fin (m + 3)) ≠ p
      · exact ⟨_, h1⟩
      refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;>
      · simp only [ne_eq, Fin.ext_iff, not_and_or, not_not] at h0 h1 ⊢
        omega
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hji.symm
    obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hjp.symm
    exact ⟨j, hji, b, p', hb, hp'⟩
  have hB : y'.obj i = y.obj i := by
    obtain ⟨j, hj, b, -, hb, -⟩ := hface i
    have h' := congrArg (fun F => F.obj b) (h j hj)
    simp only [Functor.comp_obj, cofaceFunctor_obj, hb] at h'
    exact h'.symm
  have key : ∀ p, chainPoint y i rfl p = chainPoint y' i hB p := by
    intro p
    obtain ⟨j, hj, b, p', hb, rfl⟩ := hface p
    have h1 : y.obj ((cofaceFunctor j).obj b) = y.obj i := by rw [cofaceFunctor_obj, hb]
    have h2 : y'.obj ((cofaceFunctor j).obj b) = y.obj i := by
      rw [cofaceFunctor_obj, hb]
      exact hB
    calc chainPoint y i rfl (j.succAbove p') = chainPoint y _ h1 ((cofaceFunctor j).obj p') :=
          chainPoint_congr rfl hb.symm _ _ _
      _ = chainPoint (cofaceFunctor j ⋙ y) b h1 p' := (chainPoint_whisker _ _ _ _ _).symm
      _ = chainPoint (cofaceFunctor j ⋙ y') b h2 p' := chainPoint_congr (h j hj) rfl _ _ _
      _ = chainPoint y' _ h2 ((cofaceFunctor j).obj p') := chainPoint_whisker _ _ _ _ _
      _ = chainPoint y' i hB (j.succAbove p') := chainPoint_congr rfl hb _ _ _
  refine CategoryTheory.Functor.hext (fun p => congrArg Sigma.fst (key p)) (fun p q f => ?_)
  exact ((heq_of_eq (chainPoint_inv_comp y i rfl f).symm).trans
    (heq_inv_comp (key p) (key q))).trans (heq_of_eq (chainPoint_inv_comp y' i hB f))

end Groupoid

section Fibration

variable {E : Type u} [Groupoid.{v} E] {B : Type u} [Groupoid.{v} B]

/-- A functor `P` between groupoids such that every arrow of the target whose source is the
image of an object `e` is the image of an arrow with source `e`, up to an equality of the
targets, induces a Kan fibration between the nerves. -/
theorem fibration_nerveMap_of_exists_lift (P : E ⥤ B)
    (hP : ∀ (e : E) (b : B) (β : P.obj e ⟶ b), ∃ (e' : E) (ε : e ⟶ e') (h : P.obj e' = b),
      P.map ε = β ≫ eqToHom h.symm) :
    Fibration (nerveMap P) := by
  refine fibration_of_forall_exists_lift _ (fun n i f hf b hb => ?_)
  cases n with
  | zero =>
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | i, hi⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hi with rfl | rfl
    · -- the horn is the source of the edge
      let e : ComposableArrows E 0 := SSet.yonedaEquiv (f 1 (by decide))
      let bb : ComposableArrows B 1 := SSet.yonedaEquiv b
      have h0 : e ⋙ P = cofaceFunctor 1 ⋙ bb := by
        have h1 := congrArg SSet.yonedaEquiv (hb 1 (by decide))
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1
        exact h1
      have hobj : P.obj (e.obj 0) = bb.obj 0 := congrArg (fun F => F.obj 0) h0
      obtain ⟨e', ε, h, hε⟩ := hP (e.obj 0) (bb.obj 1) (eqToHom hobj ≫ bb.map' 0 1)
      let φ : (nerve E) _⦋0 + 1⦌ := ComposableArrows.mk₁ ε
      refine ⟨SSet.yonedaEquiv.symm φ, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 1 := by
          have h1 := j.isLt
          have h2 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          exact Fin.ext (by simp; omega)
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        refine ComposableArrows.ext₁ (F := ComposableArrows.mk₁ ε ⋙ P) (G := bb) hobj h ?_
        change P.map ε = eqToHom hobj ≫ bb.map' 0 1 ≫ eqToHom h.symm
        rw [hε, Category.assoc]
    · -- the horn is the target of the edge
      let e : ComposableArrows E 0 := SSet.yonedaEquiv (f 0 (by decide))
      let bb : ComposableArrows B 1 := SSet.yonedaEquiv b
      have h0 : e ⋙ P = cofaceFunctor 0 ⋙ bb := by
        have h1 := congrArg SSet.yonedaEquiv (hb 0 (by decide))
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1
        exact h1
      have hobj : P.obj (e.obj 0) = bb.obj 1 := congrArg (fun F => F.obj 0) h0
      obtain ⟨e', ε, h, hε⟩ := hP (e.obj 0) (bb.obj 0) (eqToHom hobj ≫ inv (bb.map' 0 1))
      let φ : (nerve E) _⦋0 + 1⦌ := ComposableArrows.mk₁ (inv ε)
      refine ⟨SSet.yonedaEquiv.symm φ, fun j hj => ?_, ?_⟩
      · obtain rfl : j = 0 := by
          have h1 := j.isLt
          have h2 : j.val ≠ 1 := fun h => hj (Fin.ext h)
          exact Fin.ext (by simp; omega)
        apply SSet.yonedaEquiv.injective
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        refine ComposableArrows.ext₁ (F := ComposableArrows.mk₁ (inv ε) ⋙ P) (G := bb) h hobj ?_
        change P.map (inv ε) = eqToHom h ≫ bb.map' 0 1 ≫ eqToHom hobj.symm
        rw [Functor.map_inv]
        refine IsIso.inv_eq_of_hom_inv_id ?_
        rw [hε]
        simp
  | succ m =>
    obtain ⟨y, hy⟩ := exists_horn_filler (i := i) (fun j hj => SSet.yonedaEquiv (f j hj))
      (fun j k hj hk hjk => by
        have h := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
        exact h)
    let y' : (nerve E) _⦋m + 1 + 1⦌ := y
    refine ⟨SSet.yonedaEquiv.symm y', fun j hj => ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
      have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm y') = y' :=
        Equiv.apply_symm_apply _ _
      exact (congrArg ((nerve E).δ j) e).trans (hy j hj)
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine chain_ext_of_faces i (fun j hj => ?_)
      have h1 := congrArg SSet.yonedaEquiv (hb j hj)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at h1
      have h2 : cofaceFunctor j ⋙ y ⋙ P = SSet.yonedaEquiv (f j hj) ⋙ P := by
        rw [← hy j hj]
        rfl
      exact h2.trans h1

end Fibration

/-! ### Products -/

/-! ### Discrete fibres -/

end HigherCat
