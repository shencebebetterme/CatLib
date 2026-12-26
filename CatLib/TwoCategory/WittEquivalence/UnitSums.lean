/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.TensorCategory.Recognition
public import CatLib.TensorCategory.FaithfulOfFusion
public import CatLib.TensorCategory.FullOfUnit

@[expose] public section
open CatLib
/-! # Images of direct sums of copies of the unit -/

universe w v v₁ u u₁

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

variable {E : Type u} [Category.{v} E] [Preadditive E] [MonoidalCategory E] {B : Type u₁}
  [Category.{v₁} B] [Preadditive B] [MonoidalCategory B]

/-- A multifusion category with a fully faithful linear monoidal functor from a fusion category is
fusion: the endomorphisms of the two units agree. -/
theorem isFusion_of_fullyFaithful (k : Type w) [Field k] [Linear k E] [Linear k B] [AdmitsFusion k E]
    (hB : AdmitsMultifusion k B) (e : E ⥤ B) [e.Monoidal] [e.Additive] [e.Linear k] [e.Full]
    [e.Faithful] : AdmitsFusion k B := by
  apply hB.fusion
  let g := (End.linearEquiv (X := 𝟙_ E) (R := k)).toEquiv.trans <|
    ((Functor.FullyFaithful.ofFullyFaithful e).homEquiv.trans
    (Iso.homCongr (Functor.Monoidal.εIso e).symm (Functor.Monoidal.εIso e).symm)).trans (End.linearEquiv (R := k)).symm.toEquiv
  have hg (r : k) : algebraMap k (End (𝟙_ B)) r = g (algebraMap k (End (𝟙_ E)) r) := by
    apply End.ext
    change r • 𝟙 (𝟙_ B) = ε e ≫ e.map (r • 𝟙 (𝟙_ E)) ≫ η e
    simp [Functor.map_smul]
  exact (funext hg : ⇑(algebraMap k (End (𝟙_ B))) = _) ▸ g.bijective.comp AdmitsTensor.unit_scalars
end CatLib.TensorCategory
