/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:31:21 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.Mixing

/-! # Filling a block through a crossing or a dual pair -/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "L" => SimpleClass C
variable {X Y Z : C}
open ArtinBraid MonoidalPreadditive MonoidalLinear BraidedCategory
variable {i j k z x : SimpleClass C} {r : RibbonStructure C}

omit [BraidedCategory C] in
theorem bridge {R : (Y ⊗ X ⟶ Y ⊗ X) → Prop} (h : Closed R)
    (a : Corner R i j j) (b : Corner R i k k) {c : Y ⊗ X ⟶ Y ⊗ X} (hc : R c)
    (u : i.rep ⟶ j.rep ⊗ X) (p : j.rep ⟶ Y) (q : Y ⟶ k.rep) (v : k.rep ⊗ X ⟶ i.rep)
    (ne : u ≫ p ▷ X ≫ c ≫ q ▷ X ≫ v ≠ 0) : Corner R i j k := by
  obtain ⟨d,e⟩ := (split_of_isAlgClosed C ℂ i.rep).surjective
    (End.of (u ≫ p ▷ X ≫ c ≫ q ▷ X ≫ v))
  have eq : u ≫ p ▷ X ≫ c ≫ q ▷ X ≫ v = d • 𝟙 i.rep := by
    simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom e).symm
  have nd : d ≠ 0 := by intro z; apply ne; rw [eq,z,zero_smul]
  intro s f g t
  have w := h.smul d⁻¹ (h.comp (a s f u p) (h.comp hc (b q v g t)))
  simpa only [assoc,reassoc_of% eq,Linear.smul_comp,Linear.comp_smul,id_comp,
    inv_smul_smul₀ nd] using w

theorem TwoPaths.corner {R : ((Z ⊗ x.rep) ⊗ x.rep ⟶ (Z ⊗ x.rep) ⊗ x.rep) → Prop}
    (mix : TwoPaths r x z i j k) (h : Closed R) (old : Occurs Z z)
    (hc : R (lastCrossing x.rep Z).hom)
    (a : Corner R i j j) (b : Corner R i k k)
    (s : Edge x.rep j i) (t : Edge x.rep k i) : Corner R i j k := by
  obtain ⟨d⟩ := old
  obtain ⟨u,p,q,v,ne⟩ := mix.mixes s t
  apply bridge h a b hc u (p ≫ d.i ▷ x.rep) (d.r ▷ x.rep ≫ q) v
  have nat : (d.i ▷ x.rep) ▷ x.rep ≫ (lastCrossing x.rep Z).hom =
      (lastCrossing x.rep z.rep).hom ≫ (d.i ▷ x.rep) ▷ x.rep :=
    lastCrossing_natural x.rep d.i
  rw [comp_whiskerRight,comp_whiskerRight,assoc,assoc,reassoc_of% nat,
    ← comp_whiskerRight_assoc,← comp_whiskerRight,d.retract,id_whiskerRight,
    id_whiskerRight,id_comp]
  exact ne

omit [BraidedCategory C] in
def contract (X Z : C) [ExactPairing X X] : (Z ⊗ X) ⊗ X ⟶ (Z ⊗ X) ⊗ X :=
  (α_ Z X X).hom ≫ Z ◁ (ε_ X X ≫ η_ X X) ≫ (α_ Z X X).inv

omit [BraidedCategory C] in
theorem old_block [ExactPairing X X]
    {R : ((Z ⊗ X) ⊗ X ⟶ (Z ⊗ X) ⊗ X) → Prop}
    (h : Closed R) (cap : R (contract X Z)) (prev : ∀ p : Z ⊗ X ⟶ Z ⊗ X, R (p ▷ X))
    (old : Occurs Z i) (p : (Z ⊗ X) ⊗ X ⟶ i.rep) (q : i.rep ⟶ (Z ⊗ X) ⊗ X) :
    R (p ≫ q) := by
  obtain ⟨d⟩ := old
  suffices ∀ (f : (Z ⊗ X) ⊗ X ⟶ Z) (g : Z ⟶ (Z ⊗ X) ⊗ X), R (f ≫ g) by
    simpa only [assoc,d.retract_assoc] using this (p ≫ d.i) (d.r ≫ q)
  intro f g
  obtain ⟨f,rfl⟩ := (tensorRightHomEquiv (Z ⊗ X) X X Z).symm.surjective f
  obtain ⟨g,rfl⟩ := (tensorRightHomEquiv Z X X (Z ⊗ X)).surjective g
  simpa only [contract,whiskerLeft_comp,tensorRightHomEquiv,Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk,assoc,Iso.hom_inv_id_assoc] using h.comp (prev f) (h.comp cap (prev g))

end CatLib.BraidTower
