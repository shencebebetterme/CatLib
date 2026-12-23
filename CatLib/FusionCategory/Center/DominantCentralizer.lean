/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:59:49 +08:00
-/
module

public import CatLib.FusionCategory.Center.Transversality
public import CatLib.FusionCategory.MugerLattice
public import CatLib.TensorCategory.SubquotientTensor

/-! # Fullness from a dominant centralizing family -/

@[expose] public section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]

include k in
/-- Against a centralizing family the two crossings are inverse, so
naturality in the centralizing family forces every underlying map to be
central. Surjectivity up to subquotients suffices. -/
theorem fullOn_of_dominant_family (P Q : ObjectProperty (Center C))
    (cen : ∀ X Y, P X → Q Y → Centralizes X Y)
    (dom : IsDominant (Q.ι ⋙ Center.forget C)) : FullOn P := by
  intro X Y hx hy f V
  let a (T : C) := f ▷ T ≫ (Y.2.β T).hom
  let b (T : C) := (X.2.β T).hom ≫ T ◁ f
  have na {T U : C} (g : T ⟶ U) : X.1 ◁ g ≫ a U = a T ≫ g ▷ Y.1 := by
    unfold a
    rw [whisker_exchange_assoc,Category.assoc,← Y.2.naturality]
  have nb {T U : C} (g : T ⟶ U) : X.1 ◁ g ≫ b U = b T ≫ g ▷ Y.1 := by
    unfold b
    rw [← Category.assoc,X.2.naturality,Category.assoc,Category.assoc,whisker_exchange]
  obtain ⟨Z,T,i,p,mi,ep⟩ := dom V
  have e : a Z.obj.1 = b Z.obj.1 := by
    have r (W : Center C) (hw : P W) : (Z.obj.2.β W.1).hom ≫ (W.2.β Z.obj.1).hom = 𝟙 _ :=
      congrArg Center.Hom.f (cen W Z.obj hw Z.property).symm
    apply (cancel_epi (Z.obj.2.β X.1).hom).mp
    unfold a b
    rw [← Category.assoc,← Z.obj.2.naturality,Category.assoc,r Y hy,← Category.assoc,r X hx,
      Category.comp_id,Category.id_comp]
  have mi' : Mono (i ▷ Y.1) := by
    simpa only [tensorHom_id] using MultiringCategory.mono_tensorHom k i (𝟙 Y.1)
  have ep' : Epi (X.1 ◁ p) := by
    simpa only [id_tensorHom] using MultiringCategory.epi_tensorHom k (𝟙 X.1) p
  have t : a T = b T := by
    apply (cancel_mono (i ▷ Y.1)).mp
    rw [← na,← nb]
    exact congrArg (X.1 ◁ i ≫ ·) e
  change a V = b V
  apply (cancel_epi (X.1 ◁ p)).mp
  rw [na,nb,t]

end CatLib.FusionCenter
