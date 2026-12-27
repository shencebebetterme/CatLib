/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:20:21 +08:00
-/
import CatLib.TwoCategory.Suspension.Classification

/-! # Uniqueness of the connected suspension -/

open CatLib CatLib.TwoCategory CategoryTheory
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{u} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion k C]

example : ∃ D : LinearGrayCat.{u,u} k (Fin 1), D.IsMultifusion ∧ Simple (𝟙 (D.unit 0)) ∧
    (∀ X, Nonempty (Condensation (D.unit 0) X)) ∧
    ∀ E : LinearGrayCat.{u,u} k (Fin 1), E.IsMultifusion →
      (E.hom 0 0).Generates (fun _ : Fin 1 => E.unit 0) →
      (Suspension.Equivalent D E ↔ Nonempty (LinearBraidedEquivalence k C (E.EndUnit 0))) := by
  obtain ⟨D, hD, hs, hg, ⟨e⟩⟩ := Suspension.exists_connected k C
  have h := hD.isFiniteSemisimpleTwoCategory
  have c := (LinearTwoCat.generates_singleton_iff (D.unit 0)
    (fun x y => (h.homSemisimple x y).1.toHasFiniteBiproducts)).mp hg
  refine ⟨D, hD, hs, c, fun E hE g => ?_⟩
  rw [Suspension.equivalent_iff_loops hD hE hg g]
  exact ⟨fun a => ⟨e.trans a.some⟩, fun a => ⟨e.symm.trans a.some⟩⟩

#print axioms Suspension.exists_connected
#print axioms LinearGrayCat.IsMultifusion.reconstruction
#print axioms Gray.IsFusion.equivalent_iff_omega

example (D : LinearGrayCat.{u,u} k (Fin 1)) :
    ∃ e : Bicategory.EndCat (D.unit 0) ≌ (D.EndUnit 0)ᴹᵒᵖ,
      Nonempty e.functor.Monoidal ∧ e.functor.Additive ∧ e.functor.Linear k :=
  ⟨Bicategory.EndCat.reverseEquivalence (D.unit 0),
    ⟨inferInstance⟩, inferInstance, inferInstance⟩
