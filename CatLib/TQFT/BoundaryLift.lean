module

public import CatLib.TQFT.GeneratorComparison
public import CatLib.TQFT.PairComparison

/-!
# Transporting caps along a comparison of signed wires

Write `e_X` for the map at the word `X`. Removing the unit and tensor
constraints turns naturality of `e` at a cap into the equation saying
that `e_X` and `e_(X⁺)` are paired. This works in every planar presentation.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
namespace CatLib.TQFT.Presented.WireComparison
open Planar
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {Q : Word ι → Word ι → Type*}
    {R : Rules Q} {C : Type*} [Category* C] [MonoidalCategory C]
    {F G : Presented R ⥤ C} [F.Monoidal] [G.Monoidal]
    (e : WireComparison F G)

theorem at_unit :
    e.wordIso.hom.app (𝟙_ (Word ι)) = (εIso F).inv ≫ ε G :=
  (εIso F).eq_inv_comp.mpr e.unit

theorem at_tensor (X Y : Word ι) :
    e.wordIso.hom.app (X ⊗ Y) = (μIso F ⟨X⟩ ⟨Y⟩).inv ≫
      (e.wordIso.hom.app X ⊗ₘ e.wordIso.hom.app Y) ≫ μ G ⟨X⟩ ⟨Y⟩ :=
  (μIso F ⟨X⟩ ⟨Y⟩).eq_inv_comp.mpr (e.tensor X Y)

/-- Equivalent forms of the cap equation `ev_F ≫ e_𝟙 = e_(X⁺ ⊗ X) ≫ ev_G`. -/
theorem cap_iff (X : Word ι) :
    e.Commutes (cap X) ↔
      μ F ⟨X.reverse⟩ ⟨X⟩ ≫ F.map (ofDiagram R (cap X)) ≫ (εIso F).inv ≫ ε G =
        (e.wordIso.hom.app X.reverse ⊗ₘ e.wordIso.hom.app X) ≫
          μ G ⟨X.reverse⟩ ⟨X⟩ ≫ G.map (ofDiagram R (cap X)) := by
  unfold Commutes
  rw [e.at_unit, ← cancel_epi (μ F ⟨X.reverse⟩ ⟨X⟩)]
  erw [← Category.assoc (μ F ⟨X.reverse⟩ ⟨X⟩) (e.wordIso.hom.app (X.reverse ⊗ X)),
    e.tensor, Category.assoc]

/-- Naturality on the quotient descends to either side of any derived relation. -/
theorem of_eq {X Y : Word ι} {f g : Planar Q X Y}
    (h : ofDiagram R f = ofDiagram R g) (hf : e.Commutes f) : e.Commutes g := by
  unfold Commutes at *
  rw [← h]
  exact hf

/-- Once the cap of `X` is respected, its cup is forced by duality. -/
theorem cup_of_cap (X : Word ι)
    (h : e.Commutes (cap X)) : e.Commutes (cup X) := by
  unfold Commutes
  rw [e.at_tensor, e.at_unit, Category.assoc (εIso F).inv]
  exact MonoidalComparison.cup_of_cap F G (bends R ⟨X⟩) (e.wordIso.app X)
    (e.wordIso.app X.reverse) ((e.cap_iff X).mp h)

end CatLib.TQFT.Presented.WireComparison
