/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:43:09 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Prefix
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Coherence of the left and right actions on a strand block

The empty block acts by the right unitor. The pentagon and triangle
ensure that repeated appending and shifting give the same placement of
a word, up to an isomorphism matched in both directions.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory FusionCenter TensorLink
open MonoidalLinear MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X Y Z A B : C} {X' Y' Z' A' B' : D} [Simple X] [Simple X']
    {p : Parameters} {σ : Shape} {s : LocalRule p X σ} {t : LocalRule p X' σ}
    {n : ℕ}

def Aligned (s : LocalRule p X σ) (t : LocalRule p X' σ)
    (P : Place X X' A A') (Q : Place X X' B B') (e : A ≅ B) (e' : A' ≅ B') : Prop :=
  Matched s t P Q e.hom e'.hom ∧ Matched s t Q P e.inv e'.inv

namespace Aligned

variable {P : Place X X' Y Y'} {Q : Place X X' A A'} {R : Place X X' B B'}
    {e : Y ≅ A} {e' : Y' ≅ A'} {d : A ≅ B} {d' : A' ≅ B'}

theorem change (P : Place X X' Y Y') (e : Y ≅ A) (e' : Y' ≅ A') :
    Aligned s t P (P.change e e') e e' :=
  ⟨P.forward e e',P.backward e e'⟩

theorem symm (h : Aligned s t P Q e e') : Aligned s t Q P e.symm e'.symm :=
  ⟨h.2,h.1⟩

theorem trans (h : Aligned s t P Q e e') (g : Aligned s t Q R d d') :
    Aligned s t P R (e ≪≫ d) (e' ≪≫ d') :=
  ⟨h.1.comp g.1,g.2.comp h.2⟩

theorem right (h : Aligned s t P Q e e') (b : Strands s t B B') :
    Aligned s t (b.act P) (b.act Q) (whiskerRightIso e B) (whiskerRightIso e' B') :=
  ⟨b.right h.1,b.right h.2⟩

theorem on_left (S : Place X X' Z Z') (P : Place X X' Y Y') (e : Y ≅ A) (e' : Y' ≅ A') :
    Aligned s t (S.append P) (S.append (P.change e e'))
      (whiskerLeftIso Z e) (whiskerLeftIso Z' e') := by
  have h := (change (s:=s) (t:=t) (S.prepend P.length) (whiskerLeftIso Z P.left)
    (whiskerLeftIso Z' P.right)).symm.trans
    (change (S.prepend P.length) (whiskerLeftIso Z (P.left ≪≫ e))
      (whiskerLeftIso Z' (P.right ≪≫ e')))
  simp only [Aligned,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,
    whiskerLeftIso_hom,whiskerLeftIso_inv,← whiskerLeft_comp,Iso.inv_hom_id_assoc,
    assoc,Iso.inv_hom_id,comp_id] at h
  exact h

end Aligned

namespace Strands

def Coherent (a : Strands s t A A') : Prop :=
  ∀ {Z Z' Y Y'} (S : Place X X' Z Z') (P : Place X X' Y Y'),
    Aligned s t (a.act (S.append P)) (S.append (a.act P)) (α_ Z Y A) (α_ Z' Y' A')

omit [Simple X] in
private theorem single_iso (e : A ≅ Y) :
    whiskerRightIso (whiskerLeftIso Z e).symm X ≪≫
      (α_ Z A X) ≪≫ whiskerLeftIso Z (whiskerRightIso e X) = (α_ Z Y X) := by
  ext
  simp only [Iso.trans_hom,whiskerRightIso_hom,Iso.symm_hom,whiskerLeftIso_inv,
    whiskerLeftIso_hom,associator_naturality_middle_assoc,← whiskerLeft_comp,
    ← comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,whiskerLeft_id,comp_id]

theorem Coherent.single (s : LocalRule p X σ) (t : LocalRule p X' σ) :
    (Strands.single s t).Coherent := by
  intro Z Z' Y Y' S P
  let V := S.prepend P.length
  let u := α_ Z (tower X P.length) X
  let u' := α_ Z' (tower X' P.length) X'
  have h := ((Aligned.change V (whiskerLeftIso Z P.left)
    (whiskerLeftIso Z' P.right)).symm.right (Strands.single s t)).trans
      ((Aligned.change V.next u u').trans
        (Aligned.change (V.next.change u u') (whiskerLeftIso Z (whiskerRightIso P.left X))
          (whiskerLeftIso Z' (whiskerRightIso P.right X'))))
  dsimp only [u,u'] at h
  rw [single_iso,single_iso] at h
  exact h

variable {a : Strands s t A A'} {b : Strands s t B B'}

private theorem join_iso (Z Y A B : C) :
    (α_ (Z ⊗ Y) A B).symm ≪≫ whiskerRightIso (α_ Z Y A) B ≪≫ (α_ Z (Y ⊗ A) B) ≪≫
      whiskerLeftIso Z (α_ Y A B) = α_ Z Y (A ⊗ B) := by
  ext
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom]
  monoidal

theorem Coherent.join (h : a.Coherent) (k : b.Coherent) : (a.join b).Coherent := by
  intro Z Z' Y Y' S P
  have v := (Aligned.change (b.act (a.act (S.append P))) (α_ (Z ⊗ Y) A B)
    (α_ (Z' ⊗ Y') A' B')).symm.trans (((h S P).right b).trans
      ((k S (a.act P)).trans (Aligned.on_left S (b.act (a.act P)) (α_ Y A B) (α_ Y' A' B'))))
  rw [join_iso,join_iso] at v
  exact v

private theorem empty_iso (Z A : C) :
    whiskerRightIso (ρ_ Z).symm A ≪≫ α_ Z (𝟙_ C) A ≪≫ whiskerLeftIso Z (λ_ A) = Iso.refl _ := by
  ext
  simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,whiskerLeftIso_hom,Iso.refl_hom]
  monoidal

theorem Coherent.point (h : a.Coherent) (S : Place X X' Z Z') :
    Aligned s t (a.act S) (S.append a.point) (Iso.refl _) (Iso.refl _) := by
  let U := empty X X'
  have e : Aligned s t S (S.append U) (ρ_ Z).symm (ρ_ Z').symm := by
    have v := (Aligned.change (s:=s) (t:=t) S (ρ_ Z).symm (ρ_ Z').symm).trans
      (Aligned.change (S.change (ρ_ Z).symm (ρ_ Z').symm)
        (whiskerLeftIso Z (Iso.refl (𝟙_ C))) (whiskerLeftIso Z' (Iso.refl (𝟙_ D))))
    simp only [Aligned,Iso.trans_hom,Iso.trans_inv,whiskerLeftIso_hom,whiskerLeftIso_inv,
      Iso.refl_hom,Iso.refl_inv,whiskerLeft_id,id_comp,comp_id] at v
    exact v
  have v := (e.right a).trans ((h S U).trans (Aligned.on_left S (a.act U) (λ_ A) (λ_ A')))
  rw [empty_iso,empty_iso] at v
  exact v

theorem Coherent.matches (h : a.Coherent) {f : A ⟶ A} {f' : A' ⟶ A'}
    (v : Matched s t a.point a.point f f') : a.Matches f f' := by
  intro Z Z' S
  have w := h.point S
  simpa only [Iso.refl_hom,Iso.refl_inv,id_comp,comp_id] using
    w.1.comp ((S.append_of v).comp w.2)

end Strands
end CatLib.BraidTower
