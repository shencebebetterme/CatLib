/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:33:29 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Tensor
public import CatLib.TensorCategory.Center.Bimodule.Extension
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Checking coherence on the chosen generators

A map of central bimodules lies over a map of central objects if it
intertwines the two sets of generators. These equations are preserved
by composition and tensoring, and detect equality.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

namespace Presents
variable {Z W V : Center C} {P Q R : Center (Modules A)}
  {i : Z.1 ⟶ P.1.X} {j : W.1 ⟶ Q.1.X} {l : V.1 ⟶ R.1.X}
  {h : Presents Z P i} {k : Presents W Q j} {d : Presents V R l}

/-- The two arrows agree on generators. -/
def Over (_ : Presents Z P i) (_ : Presents W Q j) (u : P ⟶ Q) (f : Z ⟶ W) : Prop :=
  i ≫ u.f.hom = f.f ≫ j

variable {u : P ⟶ Q} {v : Q ⟶ R} {f : Z ⟶ W} {g : W ⟶ V}
  (a : h.Over k u f)

include a

theorem Over.ext {w : P ⟶ Q} (b : h.Over k w f) : u = w :=
  h.ext (Eq.trans a (Eq.symm b))

theorem Over.comp (b : k.Over d v g) : h.Over d (u ≫ v) (f ≫ g) := by
  change i ≫ u.f.hom ≫ v.f.hom = (f.f ≫ g.f) ≫ l
  unfold Over at a b
  rw [← assoc, a, assoc, b, assoc]

theorem Over.whiskerRight (d : Presents V R l) :
    (h.tensor d).Over (k.tensor d) (u ▷ R) (f ▷ V) := by
  change pair i l ≫ (u.f ▷ R.1).hom = f.f ▷ V.1 ≫ pair j l
  rw [pair_front, pair_front, assoc, front_generator_map (u := u.f) (f := f.f) a,
    whisker_exchange_assoc]

theorem Over.whiskerLeft (d : Presents V R l) :
    (d.tensor h).Over (d.tensor k) (R ◁ u) (V ◁ f) := by
  change pair l i ≫ (R.1 ◁ u.f).hom = V.1 ◁ f.f ≫ pair l j
  rw [pair_back, pair_back, assoc, back_generator_map (u := u.f) (f := f.f) a,
    whisker_exchange_assoc]

omit a
variable (h k d)

theorem over_lift (f : Z ⟶ W) : h.Over k (h.lift k f) f := h.lift_generator k f

theorem over_iso {j : Z.1 ⟶ Q.1.X} (k : Presents Z Q j) :
    h.Over k (h.iso k).hom (𝟙 Z) := h.over_lift k (𝟙 Z)

theorem over_assoc : ((h.tensor k).tensor d).Over (h.tensor (k.tensor d))
    (α_ P Q R).hom (α_ Z W V).hom := by
  change pair (pair i j) l ≫ (α_ P.1 Q.1 R.1).hom.hom =
    (α_ Z.1 W.1 V.1).hom ≫ pair i (pair j l)
  rw [pair_front, assoc, front_pair, associator_naturality_right_assoc, pair_front,
    ← whiskerLeft_comp_assoc, pair_front]

theorem over_braiding : (h.tensor k).Over (k.tensor h) (β_ P Q).hom (β_ Z W).hom := by
  change pair i j ≫ swap P Q.1 = (Z.2.β W.1).hom ≫ pair j i
  rw [pair_front, assoc, h.crossing, Z.2.naturality_assoc, pair_back]

open MonObj
theorem over_left : ((unit_presents A).tensor h).Over h (λ_ P).hom (λ_ Z).hom := by
  change pair (M := 𝟙_ (Modules A)) η[A] i ≫ (λ_ P.1).hom.hom = (λ_ Z.1).hom ≫ i
  have e : η[A] ▷ P.1.X ≫ P.1.actLeft = (λ_ P.1.X).hom := P.1.one_actLeft
  rw [pair_front, front, assoc, assoc, q_left, e, leftUnitor_naturality]

theorem over_right : (h.tensor (unit_presents A)).Over h (ρ_ P).hom (ρ_ Z).hom := by
  change pair (N := 𝟙_ (Modules A)) i η[A] ≫ (ρ_ P.1).hom.hom = (ρ_ Z.1).hom ≫ i
  have e : P.1.X ◁ η[A] ≫ P.1.actRight = (ρ_ P.1.X).hom := P.1.actRight_one
  rw [pair_back, back, assoc, assoc, q_right, e, rightUnitor_naturality]

end Presents

theorem Presents.Over.ext_of_eq {Z W : Center C} {P Q : Center (Modules A)}
    {i : Z.1 ⟶ P.1.X} {j : W.1 ⟶ Q.1.X} {h : Presents Z P i} {k : Presents W Q j}
    {u w : P ⟶ Q} {f g : Z ⟶ W} (a : h.Over k u f) (b : h.Over k w g) (e : f = g) :
    u = w := by
  subst g
  exact a.ext b

end CatLib.BimoduleCenter
