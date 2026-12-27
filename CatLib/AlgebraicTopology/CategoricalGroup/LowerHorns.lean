/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Faces
public import CatLib.AlgebraicTopology.CategoricalGroup.Subcomplex

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite

open PartialSimplex

private theorem exists_hom_target (X Y : C) :
    ∃ M, Nonempty (X ⊗ Y ⟶ M) :=
  ⟨_, ⟨𝟙 _⟩⟩

private theorem exists_hom_right_factor (h : IsCategoricalGroup C) (X Y : C) :
    ∃ M, Nonempty (X ⊗ M ⟶ Y) := by
  obtain ⟨Z, ⟨e⟩, -⟩ := h.invertible X
  exact ⟨Z ⊗ Y, ⟨(α_ _ _ _).inv ≫ e.hom ▷ Y ≫ (λ_ _).hom⟩⟩

private theorem exists_hom_left_factor (h : IsCategoricalGroup C) (X Y : C) :
    ∃ M, Nonempty (M ⊗ X ⟶ Y) := by
  obtain ⟨Z, -, ⟨e⟩⟩ := h.invertible X
  exact ⟨Y ⊗ Z, ⟨(α_ _ _ _).hom ≫ Y ◁ e.hom ≫ (ρ_ _).hom⟩⟩

theorem exists_extends_horn₂ {i : Fin 3}
    (g : (Λ[2, i] : SSet.{max u b c}) ⟶ D.nerve) :
    ∃ z, (ofHom g).Extends z := by
  have hv := hasVertices_ofHom_horn g le_rfl
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => (𝟙_ C)
  have keep : ∀ {e' : ∀ a b : Fin 3, a ≤ b → C}, (ofHom g).EdgesExtend e' →
      ∀ {a b : Fin 3} (p : a ≤ b) (j : Fin 3), j ≠ i → (∀ s, ![a, b] s ≠ j) →
        e' a b p = e a b p := fun he' a b p j hj hs =>
    (he' (pairMap p) ((mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩) 0 1 (by decide)).symm.trans
      (he (pairMap p) ((mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩) 0 1 (by decide))
  have uniq : ∀ a b c : Fin 3, a < b → b < c → a = 0 ∧ b = 1 ∧ c = 2 := by decide
  have main : ∀ (e' : ∀ a b : Fin 3, a ≤ b → C), (ofHom g).EdgesExtend e' →
      Nonempty ((e' 0 1 (by decide)) ⊗ (e' 1 2 (by decide)) ⟶
        (e' 0 2 (by decide))) → ∃ z, (ofHom g).Extends z := fun e' he' ⟨f⟩ => by
    obtain ⟨s, hs, hu, -⟩ := exists_frame_of_triple hv he' (a := (0 : Fin 3)) (b :=
      1) (c := 2)
      (by decide) (by decide) (fun hm => by
        obtain ⟨j, -, hj⟩ := (mem_ofHom_horn_iff g _).1 hm
        exact hj j (by fin_cases j <;> rfl))
      (fun p q _ => uniq _ _ _ p q) f
    exact exists_extends_of_frame hv hu hs (fun {a b c d : Fin 3} p q r _ => by omega)
      (fun {a b c d o : Fin 3} p q r s _ => by omega)
  fin_cases i
  · obtain ⟨M, ⟨f⟩⟩ := exists_hom_right_factor S.group (e 0 1 (by decide)) (e 0 2 (by decide))
    obtain ⟨e', he', hM⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => M
    refine main e' he' ?_
    rw [keep he' (show (0 : Fin 3) ≤ 1 by decide) 2 (by decide) (by decide),
      keep he' (show (0 : Fin 3) ≤ 2 by decide) 1 (by decide) (by decide),
      hM 1 2 (by decide) (by rw [mem_ofHom_horn_iff]; decide)]
    exact ⟨f⟩
  · obtain ⟨M, ⟨f⟩⟩ := exists_hom_target (e 0 1 (by decide)) (e 1 2 (by decide))
    obtain ⟨e', he', hM⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => M
    refine main e' he' ?_
    rw [keep he' (show (0 : Fin 3) ≤ 1 by decide) 2 (by decide) (by decide),
      keep he' (show (1 : Fin 3) ≤ 2 by decide) 0 (by decide) (by decide),
      hM 0 2 (by decide) (by rw [mem_ofHom_horn_iff]; decide)]
    exact ⟨f⟩
  · obtain ⟨M, ⟨f⟩⟩ := exists_hom_left_factor S.group (e 1 2 (by decide)) (e 0 2 (by decide))
    obtain ⟨e', he', hM⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => M
    refine main e' he' ?_
    rw [keep he' (show (1 : Fin 3) ≤ 2 by decide) 0 (by decide) (by decide),
      keep he' (show (0 : Fin 3) ≤ 2 by decide) 1 (by decide) (by decide),
      hM 0 1 (by decide) (by rw [mem_ofHom_horn_iff]; decide)]
    exact ⟨f⟩

theorem exists_extends_horn₃ {i : Fin 4}
    (g : (Λ[3, i] : SSet.{max u b c}) ⟶ D.nerve) :
    ∃ z, (ofHom g).Extends z := by
  have := S.group.groupoid
  have : ∀ X : C, (tensorLeft X).IsEquivalence := fun X =>
    (S.group.invertible X).isEquivalence_tensorLeft
  have : ∀ X : C, (tensorRight X).IsEquivalence := fun X =>
    (S.group.invertible X).isEquivalence_tensorRight
  have hv := hasVertices_ofHom_horn g (by decide)
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => (𝟙_ C)
  have hT : ∀ {a b c : Fin 4} (p : a ≤ b) (q : b ≤ c) (j : Fin 4), j ≠ i →
      (∀ s, ![a, b, c] s ≠ j) → (ofHom g).Mem (tripleMap p q) := fun _ _ j hj hs =>
    (mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩
  have only : ∀ {a b c : Fin 4} (p : a < b) (q : b < c),
      ¬ (ofHom g).Mem (tripleMap p.le q.le) → ∀ j, j ≠ i → j = a ∨ j = b ∨ j = c := by
    intro a b c p q hm j hj
    by_contra h
    exact hm (hT p.le q.le j hj (by simp only [not_or] at h; intro s; fin_cases s <;>
      simp [Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]))
  have hom : ∀ (a b c : Fin 4) (h : a ≤ b ∧ b ≤ c) (j : Fin 4), j ≠ i →
      (∀ s, ![a, b, c] s ≠ j) → Nonempty ((e a b h.1) ⊗ (e b c h.2) ⟶
        (e a c (h.1.trans h.2))) := fun a b c h j hj hs =>
    nonempty_hom_of_mem he h.1 h.2 (hT h.1 h.2 j hj hs)
  have step : ∀ (a b c : Fin 4) (p : a < b) (q : b < c),
      ¬ (ofHom g).Mem (tripleMap p.le q.le) →
      (∀ x y z : Fin 4, x < y → y < z →
        (∀ j, j ≠ i → j = x ∨ j = y ∨ j = z) → x = a ∧ y = b ∧ z = c) →
      Nonempty ((e a b p.le) ⊗ (e b c q.le) ⟶
        (e a c (p.le.trans q.le))) →
      (∀ (t₀ : ∀ {x y z : Fin 4} (p : x ≤ y) (q : y ≤ z),
          S.Pairing (e x y p) (e y z q) (e x z (p.trans q))), ∃ f : (e a b p.le) ⊗
          (e b c q.le) ⟶ (e a c (p.le.trans q.le)),
        ∀ (t : ∀ {x y z : Fin 4} (p : x ≤ y)
          (q : y ≤ z), S.Pairing (e x y p) (e y z q) (e x z (p.trans q))),
          (∀ (x y z : Fin 4) (h : x ≤ y ∧ y ≤ z) (j : Fin 4), j ≠ i → (∀ s, ![x, y, z] s ≠ j) →
            S.hom (t h.1 h.2) = S.hom (t₀ h.1 h.2)) →
          S.hom (t p.le q.le) = f →
          (SimplexFrame.mk e t).Square (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
            (by decide) (by decide)) →
      ∃ z, (ofHom g).Extends z := by
    intro a b c p q hm hq ⟨f₀⟩ solve
    have huniq : ∀ {x y z : Fin 4} (p' : x < y) (q' : y < z),
        ¬ (ofHom g).Mem (tripleMap p'.le q'.le) → x = a ∧ y = b ∧ z = c :=
      fun {x y z} p' q' h => hq x y z p' q' (only p' q' h)
    obtain ⟨t₀, ht₀, -, -⟩ := exists_frame_of_triple hv he p q hm huniq f₀
    obtain ⟨f, hf⟩ := solve t₀
    obtain ⟨t, ht, hu, hc⟩ := exists_frame_of_triple hv he p q hm huniq f
    refine exists_extends_of_frame hv hu ht (fun {a b c d : Fin 4} p q r _ => ?_)
      (fun {a b c d o : Fin 4} p q r s _ => by omega)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by omega
    exact hf t (fun x y z h j hj hs => congrArg S.hom
      (triangle_eq_of_mem ht ht₀ h.1 h.2 (hT h.1 h.2 j hj hs))) hc
  fin_cases i
  · refine step 1 2 3 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ => ?_
    · obtain ⟨u0⟩ := hom 0 1 2 (by decide) 3 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 0 2 3 (by decide) 1 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 1 3 (by decide) 2 (by decide) (by decide)
      exact ⟨(exists_square_face₀ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₀
        (S.hom (t₀ (x := 0) (y := 1) (z := 2) (by decide) (by decide)))
        (S.hom (t₀ (x := 0) (y := 2) (z := 3) (by decide) (by decide)))
        (S.hom (t₀ (x := 0) (y := 1) (z := 3) (by decide) (by decide)))
      refine ⟨f, fun t same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 0 1 2 (by decide) 3 (by decide) (by decide),
        same 0 2 3 (by decide) 1 (by decide) (by decide),
        same 0 1 3 (by decide) 2 (by decide) (by decide)]
      exact hf
  · refine step 0 2 3 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ => ?_
    · obtain ⟨u0⟩ := hom 0 1 2 (by decide) 3 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 1 2 3 (by decide) 0 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 1 3 (by decide) 2 (by decide) (by decide)
      exact ⟨(exists_square_face₁ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₁
        (S.hom (t₀ (x := 0) (y := 1) (z := 2) (by decide) (by decide)))
        (S.hom (t₀ (x := 1) (y := 2) (z := 3) (by decide) (by decide)))
        (S.hom (t₀ (x := 0) (y := 1) (z := 3) (by decide) (by decide)))
      refine ⟨f, fun t same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 0 1 2 (by decide) 3 (by decide) (by decide),
        same 1 2 3 (by decide) 0 (by decide) (by decide),
        same 0 1 3 (by decide) 2 (by decide) (by decide)]
      exact hf
  · refine step 0 1 3 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ => ?_
    · obtain ⟨u0⟩ := hom 0 1 2 (by decide) 3 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 1 2 3 (by decide) 0 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 2 3 (by decide) 1 (by decide) (by decide)
      exact ⟨(exists_square_face₂ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₂
        (S.hom (t₀ (x := 0) (y := 1) (z := 2) (by decide) (by decide)))
        (S.hom (t₀ (x := 1) (y := 2) (z := 3) (by decide) (by decide)))
        (S.hom (t₀ (x := 0) (y := 2) (z := 3) (by decide) (by decide)))
      refine ⟨f, fun t same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 0 1 2 (by decide) 3 (by decide) (by decide),
        same 1 2 3 (by decide) 0 (by decide) (by decide),
        same 0 2 3 (by decide) 1 (by decide) (by decide)]
      exact hf
  · refine step 0 1 2 (by decide) (by decide) (by rw [mem_ofHom_horn_iff]; decide)
      (by decide) ?_ fun t₀ => ?_
    · obtain ⟨u0⟩ := hom 1 2 3 (by decide) 0 (by decide) (by decide)
      obtain ⟨u1⟩ := hom 0 2 3 (by decide) 1 (by decide) (by decide)
      obtain ⟨u2⟩ := hom 0 1 3 (by decide) 2 (by decide) (by decide)
      exact ⟨(exists_square_face₃ u0 u1 u2).choose⟩
    · obtain ⟨f, hf⟩ := exists_square_face₃
        (S.hom (t₀ (x := 1) (y := 2) (z := 3) (by decide) (by decide)))
        (S.hom (t₀ (x := 0) (y := 2) (z := 3) (by decide) (by decide)))
        (S.hom (t₀ (x := 0) (y := 1) (z := 3) (by decide) (by decide)))
      refine ⟨f, fun t same hc => ?_⟩
      unfold SimplexFrame.Square SimplexFrame.cls
      rw [hc,
        same 1 2 3 (by decide) 0 (by decide) (by decide),
        same 0 2 3 (by decide) 1 (by decide) (by decide),
        same 0 1 3 (by decide) 2 (by decide) (by decide)]
      exact hf


end CatLib.CategoricalGroup
