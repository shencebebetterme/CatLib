/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:58 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Arc

/-! # The short side of the simplex and the interchange square

For the short path in Douglas–Reutter, Lemma 4.3.7 and Figure 13
(https://arxiv.org/pdf/1812.11933#page=90), the input and the first
intermediate object use left-associated tensor products. Transport them
to the two objects of the interchange square by the Gray associativities.
This isolates a single non-strict interchanger in the composite.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B]
  (k : Type*) [Field k] [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

namespace Reassociate
variable {X₀ X M₀ M N R D : B}

/-- Move the input of a face using an equality of objects. -/
def face (q : M₀ = M) (x : M₀ ⟶ D) (c : M ⟶ R) (z : R ⟶ D) :
    (x ⟶ (eqToHom q ≫ c) ≫ z) ≃ₗ[k] (eqToHom q.symm ≫ x ⟶ c ≫ z) := by
  subst M₀
  exact Linear.homCongr k (λ_ x).symm ((λ_ c) ▷ᵢ z)

/-- Transport the external input of the pasted faces. -/
def space (p : X₀ = X) (q : M₀ = M) (a₀ : X₀ ⟶ M₀) (a : X ⟶ M) (b : X ⟶ N)
    (h : a₀ ≫ eqToHom q = eqToHom p ≫ a) (x : M₀ ⟶ D) (y : N ⟶ D) :
    (a₀ ≫ x ⟶ (eqToHom p ≫ b) ≫ y) ≃ₗ[k] (a ≫ eqToHom q.symm ≫ x ⟶ b ≫ y) := by
  subst X₀ M₀
  exact Linear.homCongr k (eqToIso (by simpa using h =≫ x)) ((λ_ b) ▷ᵢ y)

/-- The transported square, before whiskering by the output label. -/
def square (p : X₀ = X) (q : M₀ = M) (a₀ : X₀ ⟶ M₀) (a : X ⟶ M) (b : X ⟶ N)
    (h : a₀ ≫ eqToHom q = eqToHom p ≫ a)
    (c : M ⟶ R) (d : N ⟶ R) (e : a ≫ c ≅ b ≫ d) :
    a₀ ≫ eqToHom q ≫ c ≅ (eqToHom p ≫ b) ≫ d :=
  pre (eqToHom p) e (by rw [← Category.assoc, h, Category.assoc]) (Category.assoc ..)

variable (p : X₀ = X) (q : M₀ = M)
  (a₀ : X₀ ⟶ M₀) (a : X ⟶ M) (b : X ⟶ N)
  (h : a₀ ≫ eqToHom q = eqToHom p ≫ a)
  (x : M₀ ⟶ D) (y : N ⟶ D) (c : M ⟶ R) (d : N ⟶ R) (z : R ⟶ D)

/-- Cutting away the two transports retains the given square and
the bicategorical associators at its two output corners. -/
theorem space_map (e : a ≫ c ≅ b ≫ d) (u : x ⟶ (eqToHom q ≫ c) ≫ z)
    (v : d ≫ z ⟶ y) :
    space k p q a₀ a b h x y
      (a₀ ◁ u ≫ (post (square p q a₀ a b h c d e) z (Category.assoc ..).symm
        (Category.assoc ..).symm).hom ≫ (eqToHom p ≫ b) ◁ v) =
    a ◁ face k q x c z u ≫ (α_ a c z).inv ≫ e.hom ▷ z ≫
      (α_ b d z).hom ≫ b ◁ v := by
  subst X₀ M₀
  have r : a₀ = a := by simpa using h
  subst a₀
  simp only [space, face, square, post, pre, Linear.homCongr_apply, eqToHom_refl,
    Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, eqToIso.hom,
    eqToIso.inv, id_whiskerLeft, comp_whiskerLeft, whiskerLeft_comp, comp_whiskerRight,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, whiskerLeft_eqToHom,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    Iso.symm_inv, Category.comp_id]

end Reassociate

namespace Simplex
variable {G : MonoidStructure B} (s : Simplex G)

/-- Vary only the label on the common triangle of faces 0234 and 0124. -/
abbrev with024 (z : G.obj s.e02 s.e24 ⟶ s.e04) : Simplex G := {s with t024 := z}

/-- The first incoming face boundary viewed from the interchange square. -/
abbrev shortX := eqToHom (G.assoc_obj s.e02 s.e23 s.e34).symm ≫ s.q0234.left

/-- The first face space expressed over the first corner of the square. -/
def shortFace : s.q0234.Pos ≃ₗ[k] (s.shortX ⟶ G.L s.e02 s.t234 ≫ s.t024) :=
  Reassociate.face k (G.assoc_obj s.e02 s.e23 s.e34) s.q0234.left
    (G.L s.e02 s.t234) s.t024

/-- The boundary space expressed over the input of the square. -/
def shortSpace : (s.start ⟶ s.fourth) ≃ₗ[k]
    (G.R s.t012 (G.obj s.e23 s.e34) ≫ s.shortX ⟶
      G.L (G.obj s.e01 s.e12) s.t234 ≫ s.q0124.right) :=
  Reassociate.space k (G.assoc_obj (G.obj s.e01 s.e12) s.e23 s.e34)
    (G.assoc_obj s.e02 s.e23 s.e34) s.first (G.R s.t012 (G.obj s.e23 s.e34))
    (G.L (G.obj s.e01 s.e12) s.t234) (G.RR s.t012 s.e23 s.e34)
    s.q0234.left s.q0124.right

/-- The short path in Douglas–Reutter Lemma 4.3.7 is the standard square
pasting, with the interchanger of the two disjoint contractions. -/
theorem shortSpace_map (u : s.q0234.Pos) (v : s.q0124.Pos) :
    s.shortSpace k (s.a0234.map u ≫ s.a0124.map v) =
      G.R s.t012 (G.obj s.e23 s.e34) ◁ s.shortFace k u ≫
        (α_ _ (G.L s.e02 s.t234) s.t024).inv ≫
        (G.interchanger s.t012 s.t234).hom ▷ s.t024 ≫
        (α_ _ (G.R s.t012 s.e24) s.t024).hom ≫
        G.L (G.obj s.e01 s.e12) s.t234 ◁ v := by
  simp only [Arc.map, a0234, a0124, Iso.refl_inv, Iso.refl_hom,
    Iso.symm_inv, Category.comp_id]
  erw [Category.id_comp]
  exact Reassociate.space_map k (G.assoc_obj (G.obj s.e01 s.e12) s.e23 s.e34)
    (G.assoc_obj s.e02 s.e23 s.e34) s.first (G.R s.t012 (G.obj s.e23 s.e34))
    (G.L (G.obj s.e01 s.e12) s.t234) (G.RR s.t012 s.e23 s.e34)
    s.q0234.left s.q0124.right (G.L s.e02 s.t234) (G.R s.t012 s.e24)
    s.t024 (G.interchanger s.t012 s.t234) u v

end Simplex
end CatLib.TwoCategory.StateSum.TenJ
