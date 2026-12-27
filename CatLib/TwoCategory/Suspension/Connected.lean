/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:13:44 +08:00
-/
module

public import CatLib.TwoCategory.Suspension.GrayCompletion
public import CatLib.CategoryTheory.Bicategory.HomModule.Reconstruction
public import CatLib.CategoryTheory.Bicategory.HomModule.Reverse
public import CatLib.TensorCategory.SimpleClassDuality

/-! # Reconstruction of a connected multifusion Gray monoid from its loops

The unit generates exactly when every object is a condensation of the unit.
Reconstruction at this generator gives a linear biequivalence with the right
module categories over the endomorphisms of the unit in reverse tensor order.
The order is identified by `EndCat.reverseEquivalence`.
See quantum-topology 4934c65, R1412, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
universe u w
open CategoryTheory Bicategory CatLib.TwoCategory

namespace CatLib.TwoCategory

variable {k : Type w} [Field k] {D : LinearGrayCat.{w,u} k (Fin 1)}

/-- With local finite biproducts, the finite resolutions defining
generation by one object can be combined into actual condensations. -/
theorem LinearTwoCat.generates_singleton_iff {B : LinearTwoCat.{w,u} k}
    (a : B) (hB : ∀ x y : B, Limits.HasFiniteBiproducts (x ⟶ y)) :
    B.Generates (fun _ : Fin 1 => a) ↔ ∀ b, Nonempty (Condensation a b) := by
  constructor
  · intro h b
    have := B.locallyLinear.toLocallyLinear.toLocallyAdditive
    have := hB a b
    have := hB b a
    obtain ⟨n, _, f, g, s, r, e⟩ := h b
    exact ⟨Condensation.ofResolution (f := f) (g := g) s r e⟩
  · exact fun h b => LinearTwoCat.IsCondensate.of_condensation 0 (h b).some

variable [IsAlgClosed k] [CharZero k]

/-- Right modules over the reverse-order loop category recover a connected
multifusion 2-category. The comparison is postcomposition on maps. -/
theorem LinearGrayCat.IsMultifusion.reconstruction (hD : D.IsMultifusion)
    (h : (D.hom 0 0).Generates (fun _ : Fin 1 => D.unit 0)) :
    let hB := hD.isFiniteSemisimpleTwoCategory
    let := hB.toLocallyFiniteSemisimple
    let := LocallyFiniteSemisimple.bicategoryLocallyLinear (B := (D.hom 0 0).Obj) k
    let := EndCat.monoidalPreadditive (a := D.unit 0) k
    let := EndCat.monoidalLinear (a := D.unit 0) k
    let F := homModulePseudofunctor k (hB.homSemisimple (D.unit 0))
    F.IsLinear k ∧ IsBiequivalence F := by
  intro hB _ _ _ _ _
  exact ⟨homModulePseudofunctor_isLinear k (hB.homSemisimple (D.unit 0)),
    homModulePseudofunctor_isBiequivalence_of_condensations hB _
      ((LinearTwoCat.generates_singleton_iff (D.unit 0)
        fun x y => (hB.homSemisimple x y).1.toHasFiniteBiproducts).mp h)⟩

/-- Every small braided fusion category is the braided loop category of a
connected multifusion Gray monoid with simple unit. -/
theorem Suspension.exists_connected (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [AdmitsFusion k C] [BraidedCategory C] :
    ∃ D : LinearGrayCat.{u,u} k (Fin 1), D.IsMultifusion ∧ Simple (𝟙 (D.unit 0)) ∧
      (D.hom 0 0).Generates (fun _ : Fin 1 => D.unit 0) ∧
      Nonempty (LinearBraidedEquivalence k C (D.EndUnit 0)) := by
  let := AdmitsMultitensor.rigidCategory k C
  obtain ⟨D, Φ, hΦ, hD⟩ := Suspension.exists_gray k C
  let e := Suspension.loop hΦ
  let := AdmitsFusion.of_equivalence k e.equiv
  exact ⟨D, hD, AdmitsTensor.simple_unit k (D.EndUnit 0), Suspension.generates hΦ, ⟨e⟩⟩

end CatLib.TwoCategory
