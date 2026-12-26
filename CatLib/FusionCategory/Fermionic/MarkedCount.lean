/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:40:51 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Classes
import CatLib.QuantumTopology.Marked
import CatLib.FusionCategory.ModularExtension.Relative.Torsor
import CatLib.FusionCategory.ModularExtension.Minimal.Classes
import CatLib.FusionCategory.ModularExtension.Minimal.Torsor

/-! # Sixteen marked minimal extensions

The relative product and division theorems give a bijection with the
extensions of super vector spaces. Since all sixteen Witt lifts occur,
forgetting the marking and passing to the Witt class loses no information.
-/

public section
noncomputable section
namespace CatLib.Fermionic.Extension
open CategoryTheory QuantumTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {B : SuperWitt.Model ℂ}

open CatLib.TensorCategory MinimalExtension StandardForms.GaloisSignature in
private theorem card_minimal (C : Type*) [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion ℂ C]
    (hC : CatLib.TensorCategory.IsSlightlyDegenerate ℂ C) (x : MinimalMext C) :
    Nat.card (MinimalMext C) = 16 := by
  obtain ⟨η, b, a, l, f, t, e⟩ := hC.exists_embedding_sVec
  have hη : IsBraidedFusionOver ℂ η := ⟨inferInstance, inferInstance, a, l, f, t, e.symm⟩
  let g := fun u => (existsUnique_productRel hη x u).exists.choose
  have hg (u) : productRel η x u (g u) := (existsUnique_productRel hη x u).exists.choose_spec
  have bij : Function.Bijective g := by
    constructor
    · intro u v h
      exact (existsUnique_productRel_div hη x (g v)).unique (h ▸ hg u) (hg v)
    · intro y
      obtain ⟨u, hu, _⟩ := existsUnique_productRel_div hη x y
      exact ⟨u, (existsUnique_productRel hη x u).unique (hg u) hu⟩
  exact (Nat.card_congr (Equiv.ofBijective g bij).symm).trans card_minimalMext_sVec

/-- Sixteen extensions up to equivalence over the given base, without
assuming an initial extension or a unitary structure. -/
theorem card (B : SuperWitt.Model ℂ) : Nat.card (Classes B) = 16 := by
  let := AdmitsFusion.ofExisting ℂ B.C
  exact (Nat.card_congr (minimalClasses B)).trans
    (card_minimal B.C (slightlyDegenerate_iff.mpr ⟨B.base⟩) (minimalClasses B (origin B).cls))

instance : Finite (Classes B) := Nat.finite_of_card_ne_zero ((card B).symm ▸ by decide)

/-- Passing to the target Witt class gives a bijection onto the full fiber. -/
theorem bijective (B : SuperWitt.Model ℂ) : Function.Bijective (toFiber (B := B)) :=
  (Nat.bijective_iff_surjective_and_card _).mpr
    ⟨toFiber_surjective B, (card B).trans (SuperWitt.card_fiber _).symm⟩

theorem witt_injective : Function.Injective (witt (B := B)) :=
  fun _ _ h => (bijective B).injective (Subtype.ext h)

/-- The class remembers the embedding up to monoidal natural isomorphism. -/
theorem over_iff {X Y : Witt.Model ℂ} {i : LinearBraidedEmbedding ℂ B.C X.C}
    {j : LinearBraidedEmbedding ℂ B.C Y.C} (hi : SuperWitt.IsMinimalExtension B X i)
    (hj : SuperWitt.IsMinimalExtension B Y j) :
    i.Over j ↔ Witt.classOf X = Witt.classOf Y :=
  (cls_eq_iff (M := ⟨X, i, hi⟩) (N := ⟨Y, j, hj⟩)).symm.trans witt_injective.eq_iff.symm

/-- If the targets are equivalent, there exists a braided equivalence
compatible with the chosen embeddings. -/
theorem over_iff_braided {X Y : Witt.Model ℂ} {i : LinearBraidedEmbedding ℂ B.C X.C}
    {j : LinearBraidedEmbedding ℂ B.C Y.C} (hi : SuperWitt.IsMinimalExtension B X i)
    (hj : SuperWitt.IsMinimalExtension B Y j) :
    i.Over j ↔ Nonempty (LinearBraidedEquivalence ℂ X.C Y.C) :=
  ⟨fun ⟨e, _⟩ => ⟨e⟩, fun ⟨e⟩ => (over_iff hi hj).mpr (Witt.of_equivalence e)⟩

/-- A prescribed lift determines a unique marked extension class. -/
theorem existsUnique_of_baseChange (x : WittGroup ℂ)
    (hx : SuperWitt.baseChange ℂ x = SuperWitt.classOf B) :
    ∃! a : Classes B, witt a = x := by
  obtain ⟨a, ha⟩ := toFiber_surjective B ⟨x, hx⟩
  have e : witt a = x := congrArg Subtype.val ha
  exact ⟨a, e, fun b hb => witt_injective (hb.trans e.symm)⟩

end CatLib.Fermionic.Extension
