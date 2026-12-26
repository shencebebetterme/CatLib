/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Surjective equivalences of linear Gray categories.
-/
public import Canon.HigherFusion.FusionTwo.Classification.Multifusion
public import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
public import Canon.Lemmas.ShortProofs.HigherFusion.FiniteSemisimpleTransfer
public import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

@[expose] public section
/-! # Surjective equivalences -/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- A surjective equivalence is a weak equivalence. -/
theorem isWeakEquivalence_of_surjective {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {Φ : D ⟶ D'}
    (hs : ∀ i j, Function.Surjective (Φ.obj i j))
    (hΦ : ∀ i j x y, ((Φ.fn i j).map x y).IsEquivalence) :
    LinearGrayCat.Functor.IsWeakEquivalence Φ where
  isEquivalence := hΦ
  generates i j y := by
    obtain ⟨x, rfl⟩ := hs i j y
    exact (generates_id _ x).map (Φ.fn i j)

/-- Functors to 1-morphisms that agree up to their ends are equivalences together. -/
theorem isEquivalence_of_heq {A : Type*} [Category A] {B : LinearTwoCat.{w, u} k} {a b a' b' : B}
    (ha : a = a') (hb : b = b') {P : A ⥤ (a ⟶ b)} {Q : A ⥤ (a' ⟶ b')} (h : HEq P Q)
    [P.IsEquivalence] : Q.IsEquivalence := by
  subst ha hb
  obtain rfl := eq_of_heq h
  assumption

/-- Tensoring with a unit is an equivalence. -/
theorem isEquivalence_left_unit {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j : ι} :
    (D.left (l := j) (D.unit i)).IsEquivalence :=
  ⟨fun x y => isEquivalence_of_heq (P := 𝟭 (x ⟶ y)) (D.unit_tensor x).symm (D.unit_tensor y).symm
    (D.left_unit x y).symm, fun c => ⟨c, by rw [D.unit_tensor]; exact ⟨.id c⟩⟩⟩

end FurtherProofs.MultifusionClassification
