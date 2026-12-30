/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected proofs adapted for CatLib from quantum-topology cc485809,
KinkDual and GCentre/Ribbon.
-/
module

public import CatLib.TensorCategory.PivotalDim.Properties
public import CatLib.TensorCategory.Pivotal.Rotation
public import CatLib.TensorCategory.Pivotal.Linear.Properties
public import CatLib.TensorCategory.Pivotal.IteratedTrace.Properties

/-!
# The two contractions of a crossed twist

For a simple strand the two closures of an endomorphism of its
tensor square compare by exchange of partial traces. Only equality of
the two dimensions of that strand is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [p : PivotalStructure C]
attribute [local instance] leftDualPairing

/-- The kink of `d` carries the evaluation of `X` to `e⁻¹` followed by the other evaluation. -/
theorem kink_whiskerRight_evaluation {k : Type*} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hp : p.IsSpherical) {X Y : C}
    (e : X ⊗ (Xᘁ : C) ≅ Y ⊗ X) (d : Y ⊗ Y ⟶ (Xᘁ : C) ⊗ Y)
    (H : d ▷ X ≫ (α_ (Xᘁ : C) Y X).hom ≫
        (Xᘁ : C) ◁ (e.inv ≫ ε_ (Xᘁ : C) X) ≫ (ρ_ (Xᘁ : C)).hom =
      (α_ Y Y X).hom ≫ Y ◁ e.inv ≫ (α_ Y X (Xᘁ : C)).inv ≫
        (e.inv ≫ ε_ (Xᘁ : C) X) ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom)
    (hend : ∀ f : (Xᘁ : C) ⟶ (Xᘁ : C), ∃ c : k, f = c • 𝟙 _)
    (hschur : ∀ f : Y ⟶ (Xᘁ : C), f ≠ 0 → IsIso f)
    (hdim : leftTrace (𝟙 (Xᘁ : C)) ≠ 0) :
    Pivotal.rightPartialTrace Y (Yᘁ : C) d ▷ X ≫ ε_ X (Xᘁ : C) =
      e.inv ≫ ε_ (Xᘁ : C) X := by
  set E : Y ⊗ X ⟶ 𝟙_ C := e.inv ≫ ε_ (Xᘁ : C) X with hE
  let L : Y ⟶ (Xᘁ : C) := (ρ_ Y).inv ≫ Y ◁ η_ X (Xᘁ : C) ≫ (α_ Y X (Xᘁ : C)).inv ≫
    E ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom
  have hL : L ▷ X ≫ ε_ X (Xᘁ : C) = E := by
    dsimp only [L]
    calc _ = 𝟙 _ ⊗≫ Y ◁ η_ X (Xᘁ : C) ▷ X ⊗≫
          (E ▷ ((Xᘁ : C) ⊗ X) ≫ 𝟙_ C ◁ ε_ X (Xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ⊗≫ E ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hP0 : 𝟙 (Xᘁ : C) ≠ 0 := fun h0 => hdim (by
    rw [leftTrace_eq, h0]
    simp [Pivotal.rightTrace])
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hL
    have hε : ε_ (Xᘁ : C) X = 0 := by
      rw [← e.hom_inv_id_assoc (ε_ (Xᘁ : C) X), ← hE, ← hL, comp_zero]
    have z := ExactPairing.evaluation_coevaluation (Xᘁ : C) X
    rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at z
    refine hP0 ?_
    calc 𝟙 (Xᘁ : C) = (λ_ _).inv ≫ ((λ_ (Xᘁ : C)).hom ≫ (ρ_ (Xᘁ : C)).inv) ≫ (ρ_ _).hom := by simp
      _ = 0 := by rw [← z]; simp
  have := hschur L hL0
  let N : (Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ (Xᘁ : C) :=
    𝟙 _ ⊗≫ (Xᘁ : C) ◁ Y ◁ η_ X (Xᘁ : C) ⊗≫ (Xᘁ : C) ◁ e.inv ▷ (Xᘁ : C) ⊗≫
      ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _
  have hd : d ≫ (Xᘁ : C) ◁ L = L ▷ Y ≫ N := by
    dsimp only [L, N]
    calc _ = 𝟙 _ ⊗≫ (d ▷ 𝟙_ C ≫ ((Xᘁ : C) ⊗ Y) ◁ η_ X (Xᘁ : C)) ⊗≫
          (Xᘁ : C) ◁ E ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Y ⊗ Y) ◁ η_ X (Xᘁ : C) ⊗≫ (d ▷ X ≫ (α_ (Xᘁ : C) Y X).hom ≫
          (Xᘁ : C) ◁ E ≫ (ρ_ (Xᘁ : C)).hom) ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ Y ◁ η_ X (Xᘁ : C) ⊗≫ Y ◁ e.inv ▷ (Xᘁ : C) ⊗≫
          E ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by rw [H]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ Y ◁ η_ X (Xᘁ : C) ⊗≫
          (Y ◁ (e.inv ▷ (Xᘁ : C)) ≫ L ▷ ((X ⊗ (Xᘁ : C)) ⊗ (Xᘁ : C))) ⊗≫
            ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← hL]; monoidal
      _ = 𝟙 _ ⊗≫ (Y ◁ (Y ◁ η_ X (Xᘁ : C)) ≫ L ▷ (Y ⊗ (X ⊗ (Xᘁ : C)))) ⊗≫
          (Xᘁ : C) ◁ e.inv ▷ (Xᘁ : C) ⊗≫
            ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hd' : d = L ▷ Y ≫ N ≫ (Xᘁ : C) ◁ inv L := by
    rw [← reassoc_of% hd, ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  let D : (Xᘁ : C) ⊗ (Xᘁ : C) ⟶ (Xᘁ : C) ⊗ (Xᘁ : C) := (Xᘁ : C) ◁ inv L ≫ N
  have hright : Pivotal.rightPartialTrace Y (Yᘁ : C) d =
      L ≫ Pivotal.rightPartialTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C) D := by
    rw [hd', Pivotal.rightPartialTrace_comp_left,
      Pivotal.rightPartialTrace_cyclic _ _ _ _ (inv L) (matesAgree (inv L))]
  have hN : Pivotal.leftPartialTrace (Xᘁ : C) X N = L := by
    dsimp only [Pivotal.leftPartialTrace, N, L]
    calc _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ (Y ⊗ 𝟙_ C) ≫
          (X ⊗ (Xᘁ : C)) ◁ (Y ◁ η_ X (Xᘁ : C))) ⊗≫ X ◁ (Xᘁ : C) ◁ e.inv ▷ (Xᘁ : C) ⊗≫
          X ◁ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            ε_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ η_ X (Xᘁ : C) ⊗≫ (η_ X (Xᘁ : C) ▷ ((Y ⊗ X) ⊗ (Xᘁ : C)) ≫
          (X ⊗ (Xᘁ : C)) ◁ (e.inv ▷ (Xᘁ : C))) ⊗≫
          X ◁ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            ε_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ Y ◁ η_ X (Xᘁ : C) ⊗≫ e.inv ▷ (Xᘁ : C) ⊗≫
          (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ ((Xᘁ : C) ⊗ (Xᘁ : C)) ⊗≫
            ε_ (Xᘁ : C) X ▷ (Xᘁ : C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'', hE]; monoidal
  have hleft : Pivotal.leftPartialTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C) D = 𝟙 _ := by
    rw [← Pivotal.leftPartialTrace_eq_of_matesAgree (Xᘁ : C) X ((Xᘁ : C)ᘁ : C)
        (matesAgree_id_rightDual X) D, Pivotal.leftPartialTrace_comp_left, hN,
      IsIso.inv_hom_id]
  obtain ⟨c, hc⟩ := hend (Pivotal.rightPartialTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C) D)
  have hc1 : c = 1 := by
    have ht := Pivotal.rightTrace_leftPartialTrace (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
      (Xᘁ : C) ((Xᘁ : C)ᘁ : C) D
    have e : leftTrace (𝟙 (Xᘁ : C)) = rightTrace (𝟙 (Xᘁ : C)) := by
      simpa only [leftTrace, rightTrace, PivotalStructure.leftTrace_id, PivotalStructure.rightTrace_id]
        using congrArg End.asHom (hp (Xᘁ : C))
    rw [hleft, hc, Pivotal.leftTrace_smul, ← leftTrace_eq, ← rightTrace_eq, ← e] at ht
    exact smul_left_injective k hdim (a₁ := c) (a₂ := 1) (by simpa using ht.symm)
  rw [hright, hc, hc1, one_smul, Category.comp_id, hL]

/-- Closing `e` along `X` and applying a morphism that lies over the evaluation of `X` gives the
inverse of `e'` followed by the other evaluation. -/
theorem rightPartialTrace_comp_crossed_evaluation {X B B' : C} (e : X ⊗ X ≅ B ⊗ X)
    (e' : X ⊗ (Xᘁ : C) ≅ B' ⊗ X) (εT : B' ⊗ B ⟶ 𝟙_ C)
    (h1 : εT ▷ X = (α_ B' B X).hom ≫ B' ◁ e.inv ≫ (α_ B' X X).inv ≫ e'.inv ▷ X ≫
      (α_ X (Xᘁ : C) X).hom ≫ X ◁ ε_ X (Xᘁ : C) ≫ (ρ_ X).hom ≫ (λ_ X).inv) :
    B' ◁ Pivotal.rightPartialTrace X (Xᘁ : C) e.hom ≫ εT = e'.inv ≫ ε_ (Xᘁ : C) X := by
  dsimp only [Pivotal.rightPartialTrace]
  calc _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X (Xᘁ : C) ⊗≫ B' ◁ e.hom ▷ (Xᘁ : C) ⊗≫
        ((B' ⊗ B) ◁ ε_ (Xᘁ : C) X ≫ εT ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X (Xᘁ : C) ⊗≫ B' ◁ e.hom ▷ (Xᘁ : C) ⊗≫
        (εT ▷ X) ▷ (Xᘁ : C) ⊗≫ ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B' ◁ X ◁ η_ X (Xᘁ : C) ⊗≫ B' ◁ (e.hom ≫ e.inv) ▷ (Xᘁ : C) ⊗≫
        e'.inv ▷ X ▷ (Xᘁ : C) ⊗≫ X ◁ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [h1]; monoidal
    _ = 𝟙 _ ⊗≫ ((B' ⊗ X) ◁ η_ X (Xᘁ : C) ≫ e'.inv ▷ (X ⊗ (Xᘁ : C))) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (Xᘁ : C) ⊗≫ ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ e'.inv ⊗≫ X ◁ ((Xᘁ : C) ◁ η_ X (Xᘁ : C) ⊗≫ ε_ X (Xᘁ : C) ▷ (Xᘁ : C)) ⊗≫
        ε_ (Xᘁ : C) X ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

end CatLib.ChosenPivotal
