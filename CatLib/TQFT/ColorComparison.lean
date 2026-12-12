module

public import CatLib.TQFT.BoundaryLift
public import CatLib.TQFT.WireComparison

/-!
# Comparing signed strands from positive colors

For `a : ι` send `up a` through the given isomorphism and `down a` through
the comparison of duals determined by the evaluation cap. On tensors use
the monoidal comparison in the given order of the factors.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
namespace CatLib.TQFT.Presented
open Planar
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*}
    {R : Rules Q} {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : Presented R ⥤ C) [F.Monoidal] [G.Monoidal]
    (u : ∀ a : ι, F.obj ⟨.of (.up a)⟩ ≅ G.obj ⟨.of (.up a)⟩)

/-- A negative letter is sent through the dual comparison of its positive partner. -/
def compareLetter : ∀ s : Strand ι, F.obj ⟨.of s⟩ ≅ G.obj ⟨.of s⟩
  | .up a => u a
  | .down a =>
    MonoidalComparison.dualIso F G (bends R ⟨.of (.up a)⟩) (u a)

/-- Extend color isomorphisms to a monoidal comparison of all signed words. -/
def compareColors : WireComparison F G where
  wordIso := wireIso F G (compareLetter F G u)
  unit := wireIso_unit F G _
  tensor := wireIso_tensor F G _

theorem compareColors_up (a : ι) :
    (compareColors F G u).wordIso.hom.app (.of (.up a)) = (u a).hom :=
  wireIso_of F G (compareLetter F G u) (.up a)

/-- The cap of an upward strand intertwines the two induced comparisons. -/
theorem compareColors_cap (a : ι) :
    (compareColors F G u).Commutes (cap (.of (.up a))) := by
  apply ((compareColors F G u).cap_iff _).mpr
  change _ = ((wireIso F G (compareLetter F G u)).hom.app (.of (.down a)) ⊗ₘ
    (wireIso F G (compareLetter F G u)).hom.app (.of (.up a))) ≫ _
  rw [wireIso_of, wireIso_of]
  exact MonoidalComparison.dualIso_cap F G (bends R ⟨.of (.up a)⟩) (u a)

end CatLib.TQFT.Presented
