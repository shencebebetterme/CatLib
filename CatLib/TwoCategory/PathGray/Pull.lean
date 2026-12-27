/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.CentralizerFunctor
public import CatLib.TwoCategory.PathGray.Push
public import CatLib.TwoCategory.StrictIdentified

@[expose] public section
/-! # Identifications along strict equivalences -/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory CatLib.TwoCategory LinearTwoCat CatLib.TensorCategory

namespace CatLib.TwoCategory.PathGray

open CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k]

/-- A braided equivalence carries a functor onto the Müger centre to one onto the Müger centre. -/
theorem essImage_comp_eq_mugerCenter {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory B] [BraidedCategory B] [MonoidalCategory C] [BraidedCategory C] {F : A ⥤ B}
    (h : F.essImage = mugerCenter B) (K : B ⥤ C) [K.Braided] [K.IsEquivalence] :
    (F ⋙ K).essImage = mugerCenter C := by
  ext c
  constructor
  · rintro ⟨a, ⟨i⟩⟩
    exact (mugerCenter C).prop_of_iso i (mugerCenter_map_of_essSurj K (h ▸ F.obj_mem_essImage a))
  · intro hc
    obtain ⟨a, ⟨i⟩⟩ : F.essImage (K.objPreimage c) :=
      h ▸ mugerCenter_of_map K ((mugerCenter C).prop_of_iso (K.objObjPreimageIso c).symm hc)
    exact ⟨a, ⟨K.mapIso i ≪≫ K.objObjPreimageIso c⟩⟩

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  (X : StrictIdentified.{w, u} (k := k) π) {D' : LinearGrayCat.{w, u} k (Fin 1)}
  (Φ : LinearGrayCat.Functor D' X.toCentralCat.toGrayCat)
  (hΦ : ∀ i j, (Φ.fn i j).IsEquivalence) (hs : ∀ i j, Function.Surjective (Φ.obj i j))
  (K : ∀ i, X.toCentralCat.toGrayCat.EndUnit i ⥤ D'.EndUnit i) [∀ i, (K i).Braided]
  (hl : ∀ i, (K i).Additive ∧ (K i).Linear k) (hK : ∀ i, K i ⋙ Φ.endMap i = 𝟭 _)
  (hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i)))

end CatLib.TwoCategory.PathGray
