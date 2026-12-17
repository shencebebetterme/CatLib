/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:43:04 +08:00
-/
module

public import CatLib.Modular.WZW.LongestTrace
public import CatLib.Modular.WZW.ActualCharacter

/-! # Central loops and actual characters of alcove simples

Closing the second strand of the longest-word double crossing yields
a natural endomorphism of the identity of the entire type-one category.
Its scalar on each alcove simple is the weight sum of the closed strand.
This construction and the symmetry of the Hopf pairing require no Weyl
character assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig FusionCenter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

private theorem slide {X X' : t.TypeOneModules k} (Y : t.TypeOneModules k) (f : X ⟶ X') :
    f ▷ Y ≫ ((h.crossing X' Y).hom ≫ (h.crossing Y X').hom) =
      ((h.crossing X Y).hom ≫ (h.crossing Y X).hom) ≫ f ▷ Y := by
  have e := h.natural X Y f (𝟙 Y)
  have e' := h.natural Y X (𝟙 Y) f
  simp only [tensorHom_id, id_tensorHom] at e e'
  rw [← Category.assoc, e, Category.assoc, e', Category.assoc]

/-- Closing a fixed strand defines a central operator on type-one modules. -/
def loop (Y : t.TypeOneModules k) : 𝟭 (t.TypeOneModules k) ⟶ 𝟭 (t.TypeOneModules k) where
  app X := (typeOne (t.quantumDatum k)).homMk (pivotalPartialRight (t.weightPivotal k)
    ((h.crossing X Y).hom.hom ≫ (h.crossing Y X).hom.hom))
  naturality {X X'} f := by
    apply (typeOne (t.quantumDatum k)).ι.map_injective
    exact pivotalPartialRight_naturality (t.weightPivotal k) Y.obj f.hom
      ((h.crossing X Y).hom.hom ≫ (h.crossing Y X).hom.hom)
      ((h.crossing X' Y).hom.hom ≫ (h.crossing Y X').hom.hom)
      (congrArg (fun g => g.hom) (h.slide Y f))

theorem loop_scalar (a : Weight t k) (Y : t.TypeOneModules k) [Fintype Y.obj.Index] :
    (h.loop Y).app a.integrableModule =
      (∑ i, t.phase k a (t.dynkinCoordinates.symm (Y.obj.p.degree i))) • 𝟙 a.integrableModule := by
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  apply WeightModule.hom_ext_of_cyclic _ _ a.alcoveVector_cyclic
  exact partial_monodromy_sum a.alcoveModule_integral Y.property
    ((h.crossing a.integrableModule Y).hom.hom ≫ (h.crossing Y a.integrableModule).hom.hom)
    (fun _ => rfl) a a.alcoveVector_highest

/-- The central character of the alcove simple at any other alcove line. -/
theorem loop_integrable (a b : Weight t k) :
    (h.loop b.integrableModule).app a.integrableModule =
      b.actualCharacter a • 𝟙 a.integrableModule := by
  let : Fintype b.integrableModule.obj.Index := b.alcoveFintype
  exact h.loop_scalar a b.integrableModule

theorem hopfLink_actual (a b : Weight t k) :
    (h.pivotal.leftTrace (doubleBraiding (h.line a) (h.line b)).hom).hom.hom.val.hom.hom (1 : ℂ) =
      h.dimension a * b.actualCharacter a := by
  let := a.alcoveFintype
  have hd : h.dimension a = ∑ i, t.pivotPhase k (a.alcoveModule.p.degree i) := by
    change (h.pivotal.leftTrace (𝟙 (h.line a))).hom.hom.val.hom.hom (1 : ℂ) = _
    rw [h.trace]
    exact t.weightPivotalDim k a.alcoveModule
  rw [h.trace, hd]
  exact trace_of_partial_scalar (X := a.alcoveModule) (Y := b.alcoveModule)
    (doubleBraiding (h.line a) (h.line b)).hom.hom.hom (b.actualCharacter a)
    (congrArg (fun f => f.hom) (h.loop_integrable a b))

theorem hopfLink_symm (a b : Weight t k) :
    h.dimension a * b.actualCharacter a = h.dimension b * a.actualCharacter b := by
  rw [← h.hopfLink_actual, ← h.hopfLink_actual b]
  suffices he : h.pivotal.leftTrace (doubleBraiding (h.line a) (h.line b)).hom =
      h.pivotal.leftTrace (doubleBraiding (h.line b) (h.line a)).hom by rw [he]
  have et (X Y : h.Modules) (f : X ⟶ Y) (g : Y ⟶ X) :
      leftQuantumTrace ((f ≫ g) ≫ h.pivotal.iso.hom.app X) =
      leftQuantumTrace ((g ≫ f) ≫ h.pivotal.iso.hom.app Y) := by
    rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc,
      ← h.pivotal.iso.hom.naturality, Category.assoc]
    rfl
  exact congrArg End.asHom (et _ _ (β_ (h.line a) (h.line b)).hom (β_ (h.line b) (h.line a)).hom)

end CatLib.WZW.DynkinType.LongestAction
