/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:53:44 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.BlockBraids
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Endomorphisms carried by corresponding blocks of strands

Matching on every left spectator allows tensor products of operators,
and thus spectral projections of twists, to be compared on larger blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory FusionCenter BraidedCategory
open MonoidalLinear MonoidalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    {D : Type*} [Category.{0} D] [FusionCategory ℂ D]
    {X Z A B : C} {X' Z' A' B' : D} [Simple X] [Simple X']
    {p : Parameters} {σ : Shape} {s : LocalRule p X σ} {t : LocalRule p X' σ}

namespace Matched
variable {P : Place X X' A A'} {f g : A ⟶ A} {f' g' : A' ⟶ A'}

theorem add (a : Matched s t P P f f') (b : Matched s t P P g g') :
    Matched s t P P (f + g) (f' + g') := by
  rw [self_iff] at a b ⊢
  simp only [Preadditive.add_comp,Preadditive.comp_add]
  exact (Both.joint s t _).add a b

theorem smul (a : Matched s t P P f f') (c : ℂ) :
    Matched s t P P (c • f) (c • f') := by
  rw [self_iff] at a ⊢
  simp only [Linear.smul_comp,Linear.comp_smul]
  exact (Both.joint s t _).smul c a

end Matched

namespace Strands

def Matches (a : Strands s t A A') (f : A ⟶ A) (f' : A' ⟶ A') : Prop :=
  ∀ {Z Z'} (P : Place X X' Z Z'), Matched s t (a.act P) (a.act P) (Z ◁ f) (Z' ◁ f')

variable {a : Strands s t A A'} {b : Strands s t B B'}
    {f g : A ⟶ A} {f' g' : A' ⟶ A'}

theorem Matches.point (h : a.Matches f f') : Matched s t a.point a.point f f' := by
  have z := a.into.comp ((h (empty X X')).comp a.out)
  simpa only [leftUnitor_naturality,Iso.inv_hom_id_assoc] using z

theorem Matches.one (a : Strands s t A A') : a.Matches (𝟙 _) (𝟙 _) := by
  intro Z Z' P
  rw [whiskerLeft_id,whiskerLeft_id]
  exact Matched.same

theorem Matches.smul (h : a.Matches f f') (c : ℂ) :
    a.Matches (c • f) (c • f') := by
  intro Z Z' P
  rw [whiskerLeft_smul,whiskerLeft_smul]
  exact (h P).smul c

theorem Matches.add (h : a.Matches f f') (l : a.Matches g g') :
    a.Matches (f + g) (f' + g') := by
  intro Z Z' P
  rw [whiskerLeft_add,whiskerLeft_add]
  exact (h P).add (l P)

theorem Matches.comp (h : a.Matches f f') (l : a.Matches g g') :
    a.Matches (f ≫ g) (f' ≫ g') := by
  intro Z Z' P
  rw [whiskerLeft_comp,whiskerLeft_comp]
  exact (h P).comp (l P)

theorem Matches.interpolate (h : a.Matches f f') (c : ℂ) (bs : List ℂ) :
    a.Matches (BraidTower.interpolate f c bs) (BraidTower.interpolate f' c bs) := by
  induction bs with
  | nil => exact one _
  | cons b bs ih =>
    rw [BraidTower.interpolate,BraidTower.interpolate]
    split
    · exact ih
    exact smul (comp (add h (smul (one a) _)) ih) _

private theorem tensor_on (Z : C) (f : A ⟶ A) (g : B ⟶ B) :
    (α_ Z A B).inv ≫ (Z ◁ f) ▷ B ≫ (Z ⊗ A) ◁ g ≫ (α_ Z A B).hom = Z ◁ (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def,whiskerLeft_comp]
  monoidal

theorem Matches.tensor {j : B ⟶ B} {j' : B' ⟶ B'}
    (h : a.Matches f f') (l : b.Matches j j') : (a.join b).Matches (f ⊗ₘ j) (f' ⊗ₘ j') := by
  intro Z Z' P
  rw [← tensor_on,← tensor_on]
  exact (a.assoc_inv b P).comp ((b.right (h P)).comp ((l (a.act P)).comp (a.assoc_hom b P)))

variable [BraidedCategory C] [BraidedCategory D]

theorem Cross.on_block (h : a.Cross b) (P : Place X X' Z Z') :
    Matched s t ((a.join b).act P) ((b.join a).act P)
      (Z ◁ (β_ A B).hom) (Z' ◁ (β_ A' B').hom) := by
  have z := (a.assoc_inv b P).comp ((h P).comp (b.assoc_hom a P))
  simpa only [swap,assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,comp_id] using z

theorem Matches.twist {r : RibbonStructure C} {r' : RibbonStructure D}
    (h : a.Matches (r.θ.hom.app A) (r'.θ.hom.app A'))
    (l : b.Matches (r.θ.hom.app B) (r'.θ.hom.app B'))
    (u : a.Cross b) (v : b.Cross a) :
    (a.join b).Matches (r.θ.hom.app (A ⊗ B)) (r'.θ.hom.app (A' ⊗ B')) := by
  rw [r.tensor,r'.tensor]
  refine Matches.comp ?_ (h.tensor l)
  intro Z Z' P
  simp only [doubleBraiding,Iso.trans_hom,whiskerLeft_comp]
  exact (u.on_block P).comp (v.on_block P)

end Strands
end CatLib.BraidTower
