/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:26:22 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Braided
public import CatLib.TwoCategory.Structural.Connected.End
public import CatLib.TwoCategory.Structural.Connected.Fusion
public import CatLib.TwoCategory.Gray.Braided.Fusion
public import CatLib.TwoCategory.Pointed.Rep.Comparison

/-! # Reconstruction of the unit component over braided fusion loops

The input to the module construction is `Ω = EndMonoidal G.unit` with
its interchange braiding. The comparison sends the unit to the regular
module and induces a braided tensor equivalence on loops. We equip the
regular endomorphisms with the braiding transported from `Ω`.
The ambient comparison is a biequivalence precisely for connected input.
This formulation makes no claim about relative tensor products of arbitrary
module objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe w v u t

namespace Component
variable {B : Type u} [Bicategory.{w,max v w} B] (k : Type t) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] (G : B) [BraidedCategory (EndMonoidal G)]
attribute [local instance] multi
local instance targetBraiding : BraidedCategory (EndMonoidal (ModCat.regular k (EndMonoidal G))) :=
  ModCat.regularBraided k (EndMonoidal G)

/-- The actual induced functor on loops preserves braiding because
the comparison with right translation is monoidal. -/
@[instance_reducible] def braidedComparison : (endComparison k G).Braided := by
  letI : (ModCat.regularEnd k (EndMonoidal G)).functor.Braided :=
    braidedAlong (ModCat.regularEnd k (EndMonoidal G))
  letI : (translationIso k G).symm.hom.IsMonoidal :=
    inferInstanceAs (translationIso k G).inv.IsMonoidal
  exact { (inferInstance : (endComparison k G).Monoidal) with
    braided := (Functor.LaxBraided.ofNatIso (translationIso k G).symm).braided }

/-- Bundled linear braided equivalence, with forward functor the
original pseudofunctor on basepoint endomorphisms. -/
def braidedEnd :
    LinearBraidedEquivalence k (EndMonoidal G) (EndMonoidal (ModCat.regular k (EndMonoidal G))) where
  equiv := (endComparison k G).asEquivalence
  braided := braidedComparison k G
  additive := inferInstanceAs (endComparison k G).Additive
  linear := inferInstanceAs ((endComparison k G).Linear k)

end Component

namespace Gray.IsFusion
variable {B : Type u} [Bicategory.{w,max v w} B] [Strict B] {k : Type t} [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [IsAlgClosed k] {G : MonoidStructure B} (h : IsFusion k G)

/-- The Eckmann–Hilton braided fusion category is recovered at the
regular object by restriction of the component comparison. -/
def regularLoops :
    letI := h.finite
    letI := endMultifusion k G.unit
    letI := G.braided
    letI := ModCat.regularBraided k (EndMonoidal G.unit)
    LinearBraidedEquivalence k (EndMonoidal G.unit)
      (EndMonoidal (ModCat.regular k (EndMonoidal G.unit))) := by
  letI := h.finite
  letI := G.braided
  exact Component.braidedEnd k G.unit

variable [CharZero k]

/-- Even for disconnected input the entire unit component is the
module bicategory of the braided fusion loops. -/
def componentReconstruction :
    letI := h.braidedLoops
    Biequivalence (Component G.unit) (ModCat.{w,max v w} k (EndMonoidal G.unit)) := by
  letI := h.finite
  exact Component.reconstruction k G.unit (FiniteSemisimple.complete (k := k)).2

theorem componentReconstruction_obj (X : Component G.unit) :
    (h.componentReconstruction.functor.obj X).carrier = (G.unit ⟶ X.obj) := rfl

/-- The reconstruction and the braided equivalence agree on every
loop, including their module-functor constraints. -/
theorem regularLoops_functor :
    letI := h.finite
    letI := endMultifusion k G.unit
    letI := G.braided
    letI := ModCat.regularBraided k (EndMonoidal G.unit)
    h.regularLoops.equiv.functor =
      h.componentReconstruction.functor.mapFunctor (Component.base G.unit)
        (Component.base G.unit) := rfl

/-- The full comparison is a biequivalence exactly when the ambient
fusion 2-category is connected. -/
theorem reconstruction_iff :
    letI := h.finite
    IsBiequivalence (Comparison.pseudofunctor G.unit k) ↔ Connected B := by
  let := h.finite
  let := h.simple
  constructor
  · intro b
    apply (Component.inclusion_iff k G.unit).mp
    refine ⟨fun X Y => inferInstanceAs (𝟭 (X.obj ⟶ Y.obj)).IsEquivalence, ?_⟩
    intro Y
    let F := Comparison.pseudofunctor G.unit k
    obtain ⟨X,⟨e⟩⟩ := h.componentReconstruction.isBiequivalence.onObjects (F.obj Y)
    exact ⟨X, (equivalent_iff_of_local_equivalence F b.onHom X.obj Y).mpr ⟨e⟩⟩
  · intro c
    exact (Comparison.reconstruction k (h.unit_generates c)).isBiequivalence

end Gray.IsFusion
end CatLib.TwoCategory
