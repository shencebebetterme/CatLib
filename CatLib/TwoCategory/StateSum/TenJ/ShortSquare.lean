/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:17:18 +08:00
-/
module

public import CatLib.TwoCategory.Rewriting
public import CatLib.TwoCategory.StateSum.TenJ.Sewing
public import CatLib.TwoCategory.StateSum.Pivotal.Front

/-! # Cutting a square with invertible mate

The bicategorical change of variables in Douglas–Reutter, Figure 13.
Bending the two strands turns the pasting into ordinary composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
open scoped Classical TensorProduct _root_.DirectSum

variable {B : Type*} [Bicategory B] {X M N R D : B}
    {a : X ⟶ M} {b : X ⟶ N} {c : M ⟶ R} {d : N ⟶ R}
    {b' : N ⟶ X} {c' : R ⟶ M} {d' : R ⟶ N}
    (hb : Bicategory.Adjunction b b') (hc : Bicategory.Adjunction c c')
    (hd : Bicategory.Adjunction d' d)

namespace StateSum.TenJ

set_option maxHeartbeats 900000 in
/-- Slide the two bends past the crossing using the mate correspondence. -/
theorem slide_square (e : a ≫ c ⟶ b ≫ d) {x : M ⟶ D} {y : N ⟶ D}
    {z : R ⟶ D} (u : x ⟶ c ≫ z) (v : d ≫ z ⟶ y) :
    hb.homEquiv₁.symm ((α_ b' a x).inv ≫ mateEquiv hb hc e ▷ x ≫
      (α_ d c' x).hom ≫ hd.homEquiv₁ (hc.homEquiv₁ u ≫ hd.homEquiv₁.symm v)) =
      a ◁ u ≫ (α_ a c z).inv ≫ e ▷ z ≫ (α_ b d z).hom ≫ b ◁ v := by
  have hd' {w : R ⟶ D} (p : w ⟶ z) :
      hd.homEquiv₁ (p ≫ hd.homEquiv₁.symm v) = d ◁ p ≫ v := by
    conv_rhs => rw [← hd.homEquiv₁.apply_symm_apply v]
    simp only [Bicategory.Adjunction.homEquiv₁_apply, whiskerLeft_comp, Category.assoc]
  rw [hd']
  obtain ⟨p, rfl⟩ := hc.homEquiv₁.symm.surjective u
  rw [Equiv.apply_symm_apply]
  have h := (mateEquiv_eq_iff hb hc e (mateEquiv hb hc e)).mp rfl
  calc
    _ = ((hb.homEquiv₁.symm (mateEquiv hb hc e)) ▷ x) ≫
          (α_ b (d ≫ c') x).hom ≫ b ◁ (α_ d c' x).hom ≫ b ◁ d ◁ p ≫ b ◁ v := by
          simp only [Bicategory.Adjunction.homEquiv₁_symm_apply]
          bicategory
    _ = a ◁ (hc.homEquiv₁.symm (𝟙 (c' ≫ x))) ≫ (α_ a c _).inv ≫
          (e ▷ (c' ≫ x) ≫ (b ≫ d) ◁ p) ≫ (α_ b d z).hom ≫ b ◁ v := by
      rw [h]
      simp only [Bicategory.Adjunction.homEquiv₁_symm_apply,
        Bicategory.Adjunction.homEquiv₂_apply]
      simp only [whiskerLeft_id, Category.comp_id]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      simp only [Bicategory.Adjunction.homEquiv₁_symm_apply, whiskerLeft_id, Category.comp_id]
      bicategory

end StateSum.TenJ

variable (k : Type*) [Field k]
    [∀ U V : B, Abelian (U ⟶ V)] [∀ U V : B, Linear k (U ⟶ V)]

section
variable [LocallyLinear k B]

/-- Linear adjunction for precomposition by a left adjoint. -/
def precompHomLinearEquiv {l : M ⟶ R} {r : R ⟶ M}
    (h : Bicategory.Adjunction l r) (x : M ⟶ D) (z : R ⟶ D) :
    (x ⟶ l ≫ z) ≃ₗ[k] (r ≫ x ⟶ z) where
  toEquiv := h.homEquiv₁
  map_add' p q := by
    change h.homEquiv₁ (p + q) = h.homEquiv₁ p + h.homEquiv₁ q
    simp only [Bicategory.Adjunction.homEquiv₁_apply, LocallyAdditive.whiskerLeft_add,
      Preadditive.add_comp]
  map_smul' t p := by
    change h.homEquiv₁ (t • p) = t • h.homEquiv₁ p
    simp only [Bicategory.Adjunction.homEquiv₁_apply, LocallyLinear.whiskerLeft_smul,
      Linear.smul_comp]

namespace StateSum.TenJ
variable (x : M ⟶ D) (y : N ⟶ D)

/-- The two face spaces on the short side, summed over the shared strand. -/
abbrev ShortChannels (c : M ⟶ R) (d : N ⟶ R) (x : M ⟶ D) (y : N ⟶ D) :=
  ⨁ i : SimpleClass (R ⟶ D), (x ⟶ c ≫ i.rep) ⊗[k] (d ≫ i.rep ⟶ y)

/-- Bend the two sides of each channel. -/
def bendChannels : ShortChannels k c d x y ≃ₗ[k]
    Semisimple.SimpleChannels k (c' ≫ x) (d' ≫ y) :=
  DirectSum.congrLinearEquiv fun i : SimpleClass (R ⟶ D) =>
    TensorProduct.congr (precompHomLinearEquiv k hc x i.rep)
      (precompHomLinearEquiv k hd i.rep y).symm

/-- Unbend the composite, passing the crossing once. -/
def unbend (m : b' ≫ a ≅ d ≫ c') : (c' ≫ x ⟶ d' ≫ y) ≃ₗ[k] (a ≫ x ⟶ b ≫ y) :=
  (precompHomLinearEquiv k hd _ y).trans <|
    (Linear.homCongr k ((α_ b' a x).symm ≪≫ whiskerRightIso m x ≪≫
      (α_ d c' x)).symm (Iso.refl y)).trans (precompHomLinearEquiv k hb _ y).symm


end StateSum.TenJ
end

namespace StateSum.TenJ
variable (x : M ⟶ D) (y : N ⟶ D)
    [IsAlgClosed k] [Fintype (SimpleClass (R ⟶ D))]
    [LocallyFiniteSemisimple k B] (m : b' ≫ a ≅ d ≫ c')

/-- The three isomorphisms of Figure 13. The top isomorphism straightens
the boundary, the bottom one is semisimple sewing. -/
def shortEquiv : ShortChannels k c d x y ≃ₗ[k] (a ≫ x ⟶ b ≫ y) := by
  let := LocallyFiniteSemisimple.finite (k := k) R D
  exact (bendChannels hc hd k x y).trans <|
    (Semisimple.compositionSewEquiv k (fun i => finrank_endomorphism_simple_eq_one k i.rep)
      _ _ (LocallyFiniteSemisimple.semisimple (k := k) _)).trans (unbend hb hd k x y m)

/-- On face vectors the equivalence is precisely pasting across the
given square. Invertibility only requires the mate to be invertible. -/
theorem shortEquiv_single (e : a ≫ c ⟶ b ≫ d) (hm : mateEquiv hb hc e = m.hom)
    (i : SimpleClass (R ⟶ D)) (u : x ⟶ c ≫ i.rep) (v : d ≫ i.rep ⟶ y) :
    shortEquiv hb hc hd k x y m (DirectSum.lof k _ _ i (u ⊗ₜ[k] v)) =
      a ◁ u ≫ (α_ a c i.rep).inv ≫ e ▷ i.rep ≫ (α_ b d i.rep).hom ≫ b ◁ v := by
  have eq := slide_square hb hc hd e u v
  rw [hm] at eq
  simp only [shortEquiv, LinearEquiv.trans_apply, bendChannels,
    DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.congr_tmul]
  change unbend hb hd k x y m (Semisimple.compositionSew k _ _
    (DirectSum.lof k _ _ i ((precompHomLinearEquiv k hc x i.rep) u ⊗ₜ[k]
      (precompHomLinearEquiv k hd i.rep y).symm v))) = _
  rw [Semisimple.compositionSew_single]
  simp only [unbend, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.symm_inv, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.comp_id, Category.assoc]
  exact eq

end StateSum.TenJ
end CatLib.TwoCategory
