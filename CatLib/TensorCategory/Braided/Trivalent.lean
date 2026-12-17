/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 09:07:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.TensorCategory.Module.ModuleBraided
import Mathlib.Tactic.Group

/-! # Braid relations on trivalent invariants of self-dual objects

A scalar crossing on the vacuum channel fixes the full monodromy on invariants
with three outgoing strands. Bending a strand gives a fourth-power identity
for the braiding on maps from the self-dual object to its tensor square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- The chosen self-duality bends an ordinary vertex into an invariant tensor. -/
private def vertexEquiv (X Y : C) (e : X ≅ Xᘁ) : (X ⟶ Y) ≃ₗ[k] (𝟙_ C ⟶ X ⊗ Y) :=
  (Linear.homCongr k (e ≪≫ (ρ_ _).symm) (Iso.refl Y)) ≪≫ₗ tensorLeftHomLinearEquiv k (𝟙_ C) X (Xᘁ : C) Y

private theorem vertexEquiv_apply (X Y : C) (e : X ≅ Xᘁ) (a : X ⟶ Y) :
    vertexEquiv (k := k) X Y e a = selfDualCup e ≫ X ◁ a := by
  change (λ_ (𝟙_ C)).inv ≫ η_ X (Xᘁ : C) ▷ (𝟙_ C) ≫ (α_ X (Xᘁ : C) (𝟙_ C)).hom ≫
    X ◁ ((((ρ_ (Xᘁ : C)).hom ≫ e.inv) ≫ a) ≫ 𝟙 Y) = _
  unfold selfDualCup
  simp only [id_tensorHom,Category.comp_id]
  monoidal

variable [BraidedCategory C]

/-- Moving the first strand around a trivalent invariant by a full double
crossing acts by the square of the scalar on the vacuum channel. -/
theorem trivalent_monodromy (X : C) (e : X ≅ Xᘁ) (μ : kˣ)
    (hμ : ∀ c : 𝟙_ C ⟶ X ⊗ X, c ≫ (β_ X X).hom = (μ : k) • c)
    (t : 𝟙_ C ⟶ X ⊗ (X ⊗ X)) :
    t ≫ (doubleBraiding X (X ⊗ X)).hom = (μ : k)^2 • t := by
  obtain ⟨a,rfl⟩ := (vertexEquiv (k := k) X _ e).surjective t
  rw [vertexEquiv_apply]
  let c := selfDualCup e
  change (c ≫ X ◁ a) ≫ (β_ X (X ⊗ X)).hom ≫ (β_ (X ⊗ X) X).hom = _
  rw [Category.assoc,BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left,← Category.assoc,← Category.assoc,hμ,
    Linear.smul_comp,hμ,Linear.smul_comp,smul_smul,pow_two]

private theorem braid_fourth {G : Type*} [Group G] (a b : G)
    (br : a*b*a = b*a*b) (ce : Commute (a*b^2*a) a) : b^4 = a*b^2*a := by
  have ab : Commute (b^2) a := by
    apply mul_left_cancel (a := a)
    apply mul_right_cancel (b := a)
    simpa only [mul_assoc] using ce.eq
  let q := a*b*a
  have conj : q*b = a*q := by
    dsimp [q]
    calc
      a*b*a*b = a*(b*a*b) := by group
      _ = _ := by rw [← br]
  have conj2 : q*b^2 = a^2*q := by
    rw [pow_two,pow_two,← mul_assoc,conj,mul_assoc,conj,mul_assoc]
  have central : Commute (b^2) q := (ab.mul_right ((Commute.refl b).pow_left 2)).mul_right ab
  have eq : b^2 = a^2 := mul_right_cancel (central.eq.trans conj2)
  rw [show b^4 = b^2*b^2 by group,eq]
  group

private def firstCrossing (X : C) : X ⊗ (X ⊗ X) ≅ X ⊗ (X ⊗ X) :=
  (α_ X X X).symm ≪≫ whiskerRightIso (β_ X X) X ≪≫ α_ X X X

private def secondCrossing (X : C) : X ⊗ (X ⊗ X) ≅ X ⊗ (X ⊗ X) := whiskerLeftIso X (β_ X X)

/-- The two adjacent braid generators on trivalent invariants satisfy the
braid relation and the scalar full-monodromy constraint. In particular the
fourth power on the nonunit channel is the square of the vacuum scalar. -/
theorem nonunit_braiding_fourth (X : C) (e : X ≅ Xᘁ) (μ : kˣ)
    (hμ : ∀ v : 𝟙_ C ⟶ X ⊗ X, v ≫ (β_ X X).hom = (μ : k) • v)
    (v : X ⟶ X ⊗ X) :
    v ≫ (doubleBraiding X X).hom ≫ (doubleBraiding X X).hom = (μ : k)^2 • v := by
  let V := 𝟙_ C ⟶ X ⊗ (X ⊗ X)
  let a : V ≃ₗ[k] V := Linear.homCongr k (Iso.refl _) (firstCrossing X)
  let b : V ≃ₗ[k] V := Linear.homCongr k (Iso.refl _) (secondCrossing X)
  have ha (t : V) : a t = t ≫ (firstCrossing X).hom := by
    change (𝟙 _ ≫ t) ≫ _ = _
    rw [Category.id_comp]
  have hb (t : V) : b t = t ≫ (secondCrossing X).hom := by
    change (𝟙 _ ≫ t) ≫ _ = _
    rw [Category.id_comp]
  have braid : a*b*a = b*a*b := by
    ext t
    change a (b (a t)) = b (a (b t))
    simp only [ha,hb,Category.assoc]
    exact t ≫= (by simpa [firstCrossing,secondCrossing,Category.assoc] using BraidedCategory.yang_baxter X X X)
  have mon (t : V) : (a*b^2*a) t = (μ : k)^2 • t := by
    change a (b (b (a t))) = _
    simp only [ha,hb,Category.assoc]
    convert trivalent_monodromy X e μ hμ t using 1
    simp [firstCrossing,secondCrossing,doubleBraiding,Category.assoc]
  have comm : Commute (a*b^2*a) a := by
    ext t
    change (a*b^2*a) (a t) = a ((a*b^2*a) t)
    simp only [mon,map_smul]
  have fourth := congrArg (fun u : V ≃ₗ[k] V => u (vertexEquiv (k := k) X _ e v)) (braid_fourth a b braid comm)
  rw [mon] at fourth
  change b (b (b (b _))) = _ at fourth
  apply (vertexEquiv (k := k) X _ e).injective
  rw [map_smul]
  simp only [hb, vertexEquiv_apply, secondCrossing, whiskerLeftIso_hom, Category.assoc] at fourth ⊢
  simpa [doubleBraiding,Category.assoc] using fourth

end CatLib
