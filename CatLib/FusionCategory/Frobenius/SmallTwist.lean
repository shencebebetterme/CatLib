/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:38:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Transport
public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.TensorCategory.Braided.Twist
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # Braided small models with the prescribed twist

A fully faithful braided functor pulls back a twist. In particular a
small model of the diagonal category has the required pivotal rotation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem exists_small_braided (C : Type*) [Category* C] [FusionCategory ℂ C] [BraidedCategory C] :
    ∃ (D : Type) (_ : SmallCategory D) (_ : FusionCategory ℂ D) (_ : BraidedCategory D)
      (e : C ≌ D), e.functor.Linear ℂ ∧ Nonempty e.functor.Braided ∧ Nonempty e.inverse.Braided := by
  let := essentiallySmall C
  let E := equivSmallModel.{0} C
  let e := Monoidal.equivalenceTransported E
  let := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let := e.fullyFaithfulInverse.additive_ofFullyFaithful
  let := linearOfFullyFaithful ℂ e.inverse e.fullyFaithfulInverse
  let := linearFunctor_ofFullyFaithful ℂ e.inverse e.fullyFaithfulInverse
  let : e.symm.functor.Additive := ‹e.inverse.Additive›
  let : e.symm.functor.Linear ℂ := ‹e.inverse.Linear ℂ›
  let : e.functor.Linear ℂ := Equivalence.inverseLinear (R := ℂ) e.symm
  let : e.symm.functor.Monoidal := inferInstanceAs e.inverse.Monoidal
  let := FusionCategory.ofMonoidalEquivalence ℂ e.symm
  exact ⟨_, inferInstance, inferInstance, inferInstance, e, inferInstance,
    ⟨inferInstance⟩, ⟨inferInstance⟩⟩

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] (G : D ⥤ C) [G.Full] [G.Faithful] [G.Braided]
    (t : BraidingTwist C)

def pulledTwist : BraidingTwist D where
  θ := NatIso.ofComponents (fun X => G.preimageIso (t.θ.app (G.obj X))) (by
    intro X Y f
    apply G.map_injective
    change G.map (f ≫ G.preimage (t.θ.hom.app (G.obj Y))) =
      G.map (G.preimage (t.θ.hom.app (G.obj X)) ≫ f)
    rw [G.map_comp, G.map_comp, G.map_preimage, G.map_preimage]
    exact t.θ.hom.naturality _)
  tensor X Y := by
    apply G.map_injective
    change G.map (G.preimage (t.θ.hom.app (G.obj (X ⊗ Y)))) =
      G.map ((doubleBraiding X Y).hom ≫ (G.preimage (t.θ.hom.app (G.obj X)) ⊗ₘ
        G.preimage (t.θ.hom.app (G.obj Y))))
    apply (cancel_epi (μ G X Y)).mp
    rw [G.map_comp, G.map_preimage, μ_map_doubleBraiding_assoc, ← μ_natural, G.map_preimage,
      G.map_preimage, ← Category.assoc, ← t.tensor]
    exact t.θ.hom.naturality _

theorem pulledTwist_trivial {A : C} (ha : t.θ.hom.app A = 𝟙 A) {X : D} (e : G.obj X ≅ A) :
    (pulledTwist G t).θ.hom.app X = 𝟙 X := by
  apply G.map_injective
  change G.map (G.preimage (t.θ.hom.app (G.obj X))) = G.map (𝟙 X)
  rw [G.map_preimage, G.map_id]
  apply (cancel_epi e.inv).mp
  have h : e.inv ≫ t.θ.hom.app (G.obj X) = t.θ.hom.app A ≫ e.inv := t.θ.hom.naturality e.inv
  rw [h, ha]
  erw [Category.id_comp, Category.comp_id]

end CatLib.Frobenius
