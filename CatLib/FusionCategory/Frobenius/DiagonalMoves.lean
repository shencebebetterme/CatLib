/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:04:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalWiring
public import CatLib.FusionCategory.Frobenius.CenterExpansion
public import CatLib.FusionCategory.Frobenius.WordCoordinates
public import CatLib.FusionCategory.Frobenius.ScalarGain
public import CatLib.FusionCategory.Center.Pivotal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Integral structural maps in the diagonal action

The center supplies the unit ball, including the chosen pivotal structure.
We transfer its arrows in pairs through the Deligne functor. This gives
the control on the expansion, the two closing strands and the closing
functional needed in §8 of Hexagon 2612.01644v2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod NNReal
attribute [local instance] FusionCategory.reverseTensor centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Source
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The part of the source unit ball used in building the two strands.
All maps live in the center and the pivot is the canonical lift. -/
structure SourceMoves (p : PivotalStructure C)
    (size : ∀ ⦃A B : Center C⦄, (A ⟶ B) → ℝ≥0) : Prop where
  id : ∀ A, size (𝟙 A) ≤ 1
  comp : ∀ {A B D} {f : A ⟶ B} {g : B ⟶ D},
    size f ≤ 1 → size g ≤ 1 → size (f ≫ g) ≤ 1
  prod : ∀ {A B D E} {f : A ⟶ B} {g : D ⟶ E},
    size f ≤ 1 → size g ≤ 1 → size (f ⊗ₘ g) ≤ 1
  assoc : ∀ A B D, size (α_ A B D).hom ≤ 1 ∧ size (α_ A B D).inv ≤ 1
  left : ∀ A, size (λ_ A).hom ≤ 1 ∧ size (λ_ A).inv ≤ 1
  right : ∀ A, size (ρ_ A).hom ≤ 1 ∧ size (ρ_ A).inv ≤ 1
  cup : ∀ A : Center C, size (η_ A (Aᘁ)) ≤ 1
  eval : ∀ A : Center C, size (ε_ A (Aᘁ)) ≤ 1
  pivot : ∀ A, size ((centerPivotal p).iso.app A).hom ≤ 1

namespace SourceMoves
variable {p : PivotalStructure C} {size : ∀ ⦃A B : Center C⦄, (A ⟶ B) → ℝ≥0}
    (h : SourceMoves p size)
include h

theorem wl (A : Center C) {B D : Center C} {f : B ⟶ D} (hf : size f ≤ 1) :
    size (A ◁ f) ≤ 1 := by
  rw [← id_tensorHom]
  exact h.prod (h.id A) hf

theorem wr {A B : Center C} {f : A ⟶ B} (hf : size f ≤ 1) (D : Center C) :
    size (f ▷ D) ≤ 1 := by
  rw [← tensorHom_id]
  exact h.prod hf (h.id D)

theorem mate {A B : Center C} {f : A ⟶ B} (hf : size f ≤ 1) : size (fᘁ) ≤ 1 :=
  h.comp (h.right _).2 (h.comp (h.wl _ (h.cup A)) (h.comp (h.wl _ (h.wr hf _))
    (h.comp (h.assoc _ _ _).2 (h.comp (h.wr (h.eval B) _) (h.left _).1))))

theorem tensorEval (A B : Center C) :
    size (ε_ (A ⊗ B) ((Bᘁ : Center C) ⊗ (Aᘁ : Center C))) ≤ 1 := by
  have e : ε_ (A ⊗ B) ((Bᘁ : Center C) ⊗ (Aᘁ : Center C)) =
      (α_ (Bᘁ : Center C) (Aᘁ : Center C) (A ⊗ B)).hom ≫
        (Bᘁ : Center C) ◁ (α_ (Aᘁ : Center C) A B).inv ≫
        (Bᘁ : Center C) ◁ (ε_ A (Aᘁ) ▷ B) ≫
        (Bᘁ : Center C) ◁ (λ_ B).hom ≫ ε_ B (Bᘁ) := by
    simp [ExactPairing.tensor_evaluation, monoidalComp]
  rw [e]
  exact h.comp (h.assoc _ _ _).1 (h.comp (h.wl _ (h.assoc _ _ _).2)
    (h.comp (h.wl _ (h.wr (h.eval A) B)) (h.comp (h.wl _ (h.left B).1) (h.eval B))))

/-- The inverse tensor-dual comparison is itself integral, because it is
a mate of the identity with respect to the tensor evaluation. -/
theorem tensorDual (A B : Center C) : size (rightDualTensorIso A B).inv ≤ 1 :=
  h.comp (h.right _).2 (h.comp (h.wl _ (h.cup (A ⊗ B)))
    (h.comp (h.wl _ (h.wr (h.id (A ⊗ B)) _)) (h.comp (h.assoc _ _ _).2
      (h.comp (h.wr (h.tensorEval A B) _) (h.left _).1))))

theorem strand (V : Center C) : size (openStrand V) ≤ 1 :=
  h.comp (h.left V).2 (h.comp (h.wr (h.cup V) V) (h.assoc _ _ _).1)

theorem block (V : Center C) : size (dualBlockIso (centerPivotal p) V).inv ≤ 1 :=
  h.comp (h.wl _ (h.pivot V)) (h.tensorDual (Vᘁ : Center C) V)

end SourceMoves
end Source

universe l v
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {Word : E → Prop} (s : WordMoves Word)
local notation "J" => T.tensor.obj

/-- Transfer of integral maps in the two factors, and both directions
of the comparison between tensor products and pairs. -/
structure PairMoves (size : ∀ ⦃A B : Center C⦄, (A ⟶ B) → ℝ≥0)
    (Allowed : Center C → Prop) : Prop where
  unit : Allowed (𝟙_ (Center C))
  tensor : ∀ {A D}, Allowed A → Allowed D → Allowed (A ⊗ D)
  dual : ∀ {A : Center C}, Allowed A → Allowed (Aᘁ : Center C)
  words : ∀ {A D : Center C}, Allowed A → Allowed D → Word (T.tensor.obj.obj (A.1, mop D.1))
  map : ∀ {A B D F : Center C}, Allowed A → Allowed B → Allowed D → Allowed F →
    ∀ (f : A ⟶ B) (g : D ⟶ F), size f ≤ 1 → size g ≤ 1 →
    s.good (T.tensor.obj.map (f.f ×ₘ g.f.mop))
  tensorator : ∀ {A B D F : Center C}, Allowed A → Allowed B → Allowed D → Allowed F →
    s.good (μ T.tensor.obj (A.1, mop B.1) (D.1, mop F.1))
  cotensorator : ∀ {A B D F : Center C}, Allowed A → Allowed B → Allowed D → Allowed F →
    s.good (δ T.tensor.obj (A.1, mop B.1) (D.1, mop F.1))

namespace PairMoves
variable {k T s} {p : PivotalStructure C} {size : ∀ ⦃A B : Center C⦄, (A ⟶ B) → ℝ≥0}
    {Allowed : Center C → Prop} (d : PairMoves k T s size Allowed) (h : SourceMoves p size)
include d h

theorem lift {A D : Center C} (hA : Allowed A) (hD : Allowed D) (b : D ⟶ A) (a : A ⟶ D)
    (hb : size b ≤ 1) (ha : size a ≤ 1) :
    s.good ((J).map (rightAdjointMate b.f ×ₘ a.f.mop)) := by
  rw [← centerRightMate_underlying]
  exact d.map (d.dual hA) (d.dual hD) hA hD _ _ (h.mate hb) ha

theorem good_join {A D : Center C} (hA : Allowed A) (hD : Allowed D) :
    s.good (join k T A.1 D.1) := by
  refine s.comp (d.tensorator (d.dual hA) hA (d.dual hD) hD) ?_
  have u := d.map (d.tensor (d.dual hA) (d.dual hD)) (d.dual (d.tensor hD hA))
    (d.tensor hD hA) (d.tensor hD hA) _ _ (h.tensorDual D A) (h.id (D ⊗ A))
  rw [centerTensorDual_inv, Center.id_f] at u
  exact u

variable {V : Center C}

/-- Both strands lift through the given central object. Only its tensor
products, its duals and the unit are used. -/
theorem good_entrance (hV : Allowed V) :
    s.good (entrance k T p V.1) := by
  let U := (Vᘁ : Center C) ⊗ V
  have hU := d.tensor (d.dual hV) hV
  have hX := d.dual hU
  have hd := d.cotensorator hV d.unit (d.tensor hX d.unit) (d.tensor hV hU)
  have hd' := d.cotensorator hX hU d.unit hV
  have hm := d.map hV (d.tensor hV (d.tensor hX d.unit)) hV (d.tensor (d.tensor hV hU) d.unit)
    _ _ (h.comp (h.strand V) (h.comp (h.wl V (h.block V))
      (h.wl V (h.right (Uᘁ : Center C)).2))) (h.comp (h.strand V) (h.right (V ⊗ U)).2)
  simp only [openStrand, Center.associator_hom_f, Center.leftUnitor_inv_f, Center.whiskerRight_f,
    Center.comp_f, Center.whiskerLeft_f, Center.rightUnitor_inv_f,
    dualBlockIso, Iso.trans_inv, centerTensorDual_inv, whiskerLeftIso_inv, Iso.symm_inv] at hm
  rw [entrance, ← id_tensorHom]
  exact s.comp hm (s.comp hd (s.prod (s.id (d.words hV d.unit)) hd'))

variable {w : AbsoluteValue k ℝ≥0} {r : PivotalStructure E} (t : WordCoordinates s r w)
include t

theorem good_exitWire (hV : Allowed V) : s.good (exitWire k T V.1) := by
  have hm := d.map (d.tensor hV d.unit) hV (d.tensor hV d.unit) hV
    _ _ (h.right V).1 (h.right V).1
  rw [exitWire, ← id_tensorHom]
  exact s.comp (s.prod (s.id (d.words hV d.unit)) (t.left (d.words d.unit hV)))
    (s.comp (d.tensorator hV d.unit d.unit hV) hm)

/-- The norm of the closure is bounded by the norm of the original
functional, using only transfer of integral source maps. -/
theorem close_le (hV : Allowed V) (R : pair k T ((V.1ᘁ : C) ⊗ V.1) ⟶ 𝟙_ E) :
    t.norm.size (closeEquiv k T p V.1 R) ≤ t.norm.size R := by
  have hu := d.tensor (d.dual hV) hV
  exact closeEquiv_le k T p V.1 t.norm (d.words hV hV) (d.words hV d.unit)
    (d.words d.unit hV) (d.words (d.dual hu) hu)
    (t.norm_good (d.good_entrance h hV)) (t.norm_good (d.good_exitWire h t hV)) R

end PairMoves
end CatLib.Frobenius.DiagonalObject
