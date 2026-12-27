/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:17:28 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardDiagramChange
public import CatLib.AlgebraicTopology.CategoricalGroup.Transport

@[expose] public section

/-! # Restricting comparisons and lifting a prism

The multiplicative comparison induced by a natural transformation
lifts to actual bimodule equivalences with balanced squares.
-/

noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory CategoricalGroup.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4900
set_option synthInstance.maxSize 4096
universe u r t
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {I : Type t} [Category.{r} I]
local notation "S" => products k B
local notation "D" => pentagon k B

namespace Comparison
variable {x : DiagramFrame (products k B) I} {y : (pentagon k B).Diagram I}
    (z : Comparison x y) {L : Type*} [Category* L]

/-- Restrict the edge equivalences and the balanced squares. -/
def comap (F : L ⥤ I) : Comparison (x.comap F) (y.comap F) where
  J f := z.J (F.map f)
  change p := z.change ((F.map_comp _ _).symm.trans (congrArg F.map p))

theorem pull_comap (F : L ⥤ I) :
    z.pull.comap F = (z.comap F).pull := rfl

/-- Choose representative functors and balanced natural isomorphisms. -/
def ofHom (t : ∀ {i j : I} (f : i ⟶ j), x.obj f ⟶ y.obj f)
    (w : ∀ {i j l : I} {f : i ⟶ j} {g : j ⟶ l} {h : i ⟶ l} (p : f ≫ g = h),
      ofProduct (x.comp p) ≫ t h = (t f ⊗ₘ t g) ≫ ofProduct (y.comp p)) :
    Comparison x y where
  J f := (ofEquivalence_surjective (t f)).choose
  change {_ _ _} {f g h} p := Classical.choice ((square_iff _ _ _ _ _).2 (by
    rw [(ofEquivalence_surjective (t f)).choose_spec,
      (ofEquivalence_surjective (t g)).choose_spec, (ofEquivalence_surjective (t h)).choose_spec]
    exact w p))

/-- The full comparison coming from a prism with trivialized vertical edges. -/
def ofNatTrans (y : (D).Diagram I) {F H : L ⥤ I} (τ : F ⟶ H)
    (v : ∀ i, y.obj (τ.app i) ≅ 𝟙_ (BrauerPicard k B)) :
    Comparison (y.comap F).toDiagramFrame (y.comap H) :=
  ofHom (y.transport τ v) (fun p => y.transport_comp τ v p)

end Comparison
end CatLib.BrauerPicard
