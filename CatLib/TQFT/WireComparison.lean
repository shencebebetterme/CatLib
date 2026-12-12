module

public import CatLib.TQFT.GeneratorComparison

/-!
# Monoidal comparison on structural wires

For strong monoidal functors `F, G` on the free monoidal category, an
isomorphism `F(s) ≅ G(s)` for each letter `s` extends uniquely to a monoidal
natural isomorphism. The unit and tensor components are forced by the unit
maps and tensorators. Naturality follows by induction on structural maps.

Applied to the signed letters of a planar presentation, this constructs the
wire part of `Presented.BoundaryComparison` before any checks on bends or
coupons. See EGNO, *Tensor Categories*, §§2.8–2.9, and Joyal and Street,
*The geometry of tensor calculus I*.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {ι C : Type*} [Category* C] [MonoidalCategory C]

namespace TensorWord
variable (F G : FreeMonoidalCategory ι ⥤ C) [F.Monoidal] [G.Monoidal]
    (u : ∀ s : ι, F.obj (.of s) ≅ G.obj (.of s))

/-- Insert the letter comparisons between the tensorators of `F` and `G`. -/
def isoAt (X : FreeMonoidalCategory ι) : F.obj X ≅ G.obj X :=
  FreeMonoidalCategory.rec (motive := fun Y => F.obj Y ≅ G.obj Y) u
    ((Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G)
    (fun A B i j => (Functor.Monoidal.μIso F A B).symm ≪≫
      (i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso G A B) X

theorem isoAt_unit : ε F ≫ (isoAt F G u (𝟙_ (FreeMonoidalCategory ι))).hom = ε G := by
  change (Functor.Monoidal.εIso F).hom ≫
    (Functor.Monoidal.εIso F).inv ≫ ε G = _
  rw [Iso.hom_inv_id_assoc]

@[reassoc] theorem isoAt_tensor (X Y : FreeMonoidalCategory ι) :
    μ F X Y ≫ (isoAt F G u (X ⊗ Y)).hom = ((isoAt F G u X).hom ⊗ₘ (isoAt F G u Y).hom) ≫ μ G X Y := by
  change (Functor.Monoidal.μIso F X Y).hom ≫ (Functor.Monoidal.μIso F X Y).inv ≫
    ((isoAt F G u X).hom ⊗ₘ (isoAt F G u Y).hom) ≫ μ G X Y = _
  rw [Iso.hom_inv_id_assoc]

private theorem isoAt_associator (X Y Z : FreeMonoidalCategory ι) :
    F.map (α_ X Y Z).hom ≫ (isoAt F G u (X ⊗ Y ⊗ Z)).hom =
      (isoAt F G u ((X ⊗ Y) ⊗ Z)).hom ≫ G.map (α_ X Y Z).hom := by
  apply (cancel_epi (μ F (X ⊗ Y) Z)).mp
  apply (cancel_epi (μ F X Y ▷ F.obj Z)).mp
  rw [associativity_assoc, isoAt_tensor, whiskerLeft_comp_tensorHom_assoc, isoAt_tensor,
    ← tensorHom_comp_whiskerLeft_assoc, isoAt_tensor_assoc, whiskerRight_comp_tensorHom_assoc,
    isoAt_tensor, ← tensorHom_comp_whiskerRight_assoc, associativity, associator_naturality_assoc]

private theorem isoAt_leftUnitor (X : FreeMonoidalCategory ι) :
    F.map (λ_ X).hom ≫ (isoAt F G u X).hom = (isoAt F G u (𝟙_ (FreeMonoidalCategory ι) ⊗ X)).hom ≫ G.map (λ_ X).hom := by
  apply (cancel_epi (μ F (𝟙_ (FreeMonoidalCategory ι)) X)).mp
  apply (cancel_epi (ε F ▷ F.obj X)).mp
  rw [← left_unitality_assoc, isoAt_tensor_assoc, whiskerRight_comp_tensorHom_assoc,
    isoAt_unit, ← tensorUnit_whiskerLeft_comp_leftUnitor_hom, leftUnitor_naturality]

private theorem isoAt_rightUnitor (X : FreeMonoidalCategory ι) :
    F.map (ρ_ X).hom ≫ (isoAt F G u X).hom = (isoAt F G u (X ⊗ 𝟙_ (FreeMonoidalCategory ι))).hom ≫ G.map (ρ_ X).hom := by
  apply (cancel_epi (μ F X (𝟙_ (FreeMonoidalCategory ι)))).mp
  apply (cancel_epi (F.obj X ◁ ε F)).mp
  rw [← right_unitality_assoc, isoAt_tensor_assoc, whiskerLeft_comp_tensorHom_assoc,
    isoAt_unit, ← whiskerRight_tensorUnit_comp_rightUnitor_hom, rightUnitor_naturality]

private theorem isoAt_inv {X Y : FreeMonoidalCategory ι} (i : X ≅ Y)
    (h : F.map i.hom ≫ (isoAt F G u Y).hom = (isoAt F G u X).hom ≫ G.map i.hom) :
    F.map i.inv ≫ (isoAt F G u X).hom = (isoAt F G u Y).hom ≫ G.map i.inv := by
  apply (cancel_epi (F.map i.hom)).mp
  rw [← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp,
    ← Category.assoc, h, Category.assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id]

/-- Every structural map `f : X ⟶ Y` respects the comparison built from the letters. -/
theorem isoAt_natural {X Y : FreeMonoidalCategory ι} (f : X ⟶ Y) :
    F.map f ≫ (isoAt F G u Y).hom = (isoAt F G u X).hom ≫ G.map f := by
  induction f using FreeMonoidalCategory.Hom.inductionOn with
  | id X => simp
  | α_hom X Y Z => exact isoAt_associator F G u X Y Z
  | α_inv X Y Z => exact isoAt_inv F G u _ (isoAt_associator F G u X Y Z)
  | l_hom X => exact isoAt_leftUnitor F G u X
  | l_inv X => exact isoAt_inv F G u _ (isoAt_leftUnitor F G u X)
  | ρ_hom X => exact isoAt_rightUnitor F G u X
  | ρ_inv X => exact isoAt_inv F G u _ (isoAt_rightUnitor F G u X)
  | comp f g hf hg =>
    rw [F.map_comp, G.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]
  | @whiskerLeft X Y Z f hf =>
    apply (cancel_epi (μ F X Y)).mp
    rw [← μ_natural_right_assoc, isoAt_tensor, whiskerLeft_comp_tensorHom_assoc, hf,
      ← tensorHom_comp_whiskerLeft_assoc, μ_natural_right, isoAt_tensor_assoc]
  | @whiskerRight X Y f Z hf =>
    apply (cancel_epi (μ F X Z)).mp
    rw [← μ_natural_left_assoc, isoAt_tensor, whiskerRight_comp_tensorHom_assoc, hf,
      ← tensorHom_comp_whiskerRight_assoc, μ_natural_left, isoAt_tensor_assoc]

/-- Extend the isomorphisms on letters to a natural isomorphism `F ≅ G`. -/
def extendIso : F ≅ G := NatIso.ofComponents (isoAt F G u) (isoAt_natural F G u)

instance extendIso_isMonoidal : (extendIso F G u).hom.IsMonoidal where
  unit := isoAt_unit F G u
  tensor := isoAt_tensor F G u

@[simp] theorem extendIso_of (s : ι) : (extendIso F G u).hom.app (.of s) = (u s).hom := rfl

/-- No other monoidal comparison can have the same components on all letters. -/
theorem extendIso_unique (i : F ≅ G) [i.hom.IsMonoidal]
    (h : ∀ s : ι, i.hom.app (.of s) = (u s).hom) : i = extendIso F G u := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  induction X with
  | of s => exact h s
  | unit =>
    apply (cancel_epi (ε F)).mp
    exact (NatTrans.IsMonoidal.unit (τ := i.hom)).trans (isoAt_unit F G u).symm
  | tensor X Y hx hy =>
    apply (cancel_epi (μ F X Y)).mp
    exact (NatTrans.IsMonoidal.tensor (τ := i.hom) X Y).trans (by rw [hx, hy]; exact (isoAt_tensor F G u X Y).symm)

end TensorWord

namespace TQFT.Presented
open Planar
variable {Q : Word ι → Word ι → Type*} {R : Rules Q}

/-- Sending a wire to its diagram class is strong monoidal with identity
comparisons. The tensor equation follows from the planar parallel move. -/
instance wiresMonoidal (R : Rules Q) : (wires R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by
      intro X Y f Z
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      have h := Related.parallel (R := R) f (𝟙 Z)
      rw [tensorHom_id] at h
      exact Quotient.sound h
    μIso_hom_natural_right := by
      intro X Y Z f
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      have h := Related.parallel (R := R) (𝟙 Z) f
      rw [id_tensorHom] at h
      exact Quotient.sound h
    associativity := by
      intro X Y Z
      simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl
    left_unitality := by
      intro X
      simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      rfl
    right_unitality := by
      intro X
      simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      rfl }

variable (F G : Presented R ⥤ C) [F.Monoidal] [G.Monoidal]
    (u : ∀ s : Strand ι, F.obj ⟨.of s⟩ ≅ G.obj ⟨.of s⟩)

/-- The monoidal comparison induced on the structural wires by the signed letters. -/
def wireIso : wires R ⋙ F ≅ wires R ⋙ G :=
  TensorWord.extendIso (wires R ⋙ F) (wires R ⋙ G) u

instance wireIso_isMonoidal : (wireIso F G u).hom.IsMonoidal :=
  TensorWord.extendIso_isMonoidal (wires R ⋙ F) (wires R ⋙ G) u

@[simp] theorem wireIso_of (s : Strand ι) :
    (wireIso F G u).hom.app (.of s) = (u s).hom := rfl

private theorem comp_wires_unit :
    ε (wires R ⋙ F) = ε F := by
  change ε F ≫ F.map (𝟙 (𝟙_ (Presented R))) = _
  rw [F.map_id, Category.comp_id]

private theorem comp_wires_tensor (X Y : Word ι) :
    μ (wires R ⋙ F) X Y = μ F ⟨X⟩ ⟨Y⟩ := by
  change μ F ⟨X⟩ ⟨Y⟩ ≫ F.map (𝟙 (⟨X⟩ ⊗ ⟨Y⟩ : Presented R)) = _
  rw [F.map_id, Category.comp_id]

/-- The unit equation for the empty wire. -/
theorem wireIso_unit : ε F ≫ (wireIso F G u).hom.app (𝟙_ (Word ι)) = ε G := by
  rw [← comp_wires_unit F, ← comp_wires_unit G]
  exact NatTrans.IsMonoidal.unit (τ := (wireIso F G u).hom)

/-- The tensor equation on arbitrary signed boundary words. -/
theorem wireIso_tensor (X Y : Word ι) :
    μ F ⟨X⟩ ⟨Y⟩ ≫ (wireIso F G u).hom.app (X ⊗ Y) =
      ((wireIso F G u).hom.app X ⊗ₘ (wireIso F G u).hom.app Y) ≫ μ G ⟨X⟩ ⟨Y⟩ := by
  rw [← comp_wires_tensor F X Y, ← comp_wires_tensor G X Y]
  exact NatTrans.IsMonoidal.tensor (τ := (wireIso F G u).hom) X Y

/-- Every monoidal comparison on wires agrees with the extension of its signed letters. -/
theorem wireIso_unique (i : wires R ⋙ F ≅ wires R ⋙ G) [i.hom.IsMonoidal]
    (h : ∀ s : Strand ι, i.hom.app (.of s) = (u s).hom) : i = wireIso F G u :=
  TensorWord.extendIso_unique (wires R ⋙ F) (wires R ⋙ G) u i h

end TQFT.Presented
end CatLib
