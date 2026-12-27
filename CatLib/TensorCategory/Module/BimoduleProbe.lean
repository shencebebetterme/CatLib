/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:38:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimodulePairEvaluation
public import CatLib.TensorCategory.Module.ActionProbe
public import CatLib.TensorCategory.Module.StableRadical
public import CatLib.TensorCategory.DeligneRigid
public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.CategoryTheory.Abelian.Endomorphisms.FiniteHoms

/-! # Free probes on finite bimodule categories

Apply the universal bilinear probe to the joint action on a projective
object. Its lineator restricts along the left and right factors by the
pair crossing construction.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)

local notation "P" => M.carrier
local notation "A" => C × Dᴹᵒᵖ

@[instance_reducible] def jointAction : MonoidalLeftAction (A) (P) :=
  RightExactLinearFunctor.action k M.pureAction

attribute [local instance] jointAction

def jointPresentation :
    PairInterchange.Presentation (BimoduleCategory.pairInterchange C D (P))
      (curriedActionMop (A) (P)) where
  iso a := Iso.refl _
  naturality {a b} f := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, MonoidalCategory.tensorHom_def']
    apply Quiver.Hom.unmop_inj
    ext m
    exact M.pureAction_map f m
  tensor a b := by
    apply Quiver.Hom.unmop_inj
    ext m
    simp only [Iso.refl_hom, Category.comp_id, id_tensorHom_id, Category.id_comp]
    change (αₗ a b m).inv = _
    rw [RightExactLinearFunctor.actionAssoc_inv]
    exact M.pureAction_join a b m

theorem jointBy (a : A) : rightExactLinear k (P) (P) (actionLeft (P) a) :=
  (M.pureAction.obj a).property

/-- The joint orbit of m, separately right exact and linear. -/
def orbit (m : P) : RightExactBilinearFunctor k C Dᴹᵒᵖ (P) := by
  refine ⟨actionRight (A) m, ?_, ?_⟩
  · intro Y
    refine rightExactLinear_of_iso (rightExactLinear_comp k (P)
      (M.leftAt m) (M.rightBy Y.unmop)) (NatIso.ofComponents (fun _ => Iso.refl _) ?_)
    intro X Z f
    change ((f ⊵ₗ m) ⊵ᵣ Y.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ ((f ⊵ₗ m) ⊵ᵣ Y.unmop) ≫
      ((Z ⊙ₗ m) ⊴ᵣ 𝟙 Y.unmop)
    simp
  · intro X
    have h : rightExactLinear k Dᴹᵒᵖ (P) (actionRight Dᴹᵒᵖ (X ⊙ₗ m)) :=
      ⟨LinearModuleCategory.rightExact_right (k := k) _, inferInstance⟩
    refine rightExactLinear_of_iso h (NatIso.ofComponents (fun _ => Iso.refl _) ?_)
    intro Y Z f
    change ((X ⊙ₗ m) ⊴ᵣ f.unmop) ≫ 𝟙 _ = 𝟙 _ ≫ ((𝟙 X ⊵ₗ m) ⊵ᵣ Y.unmop) ≫
      ((X ⊙ₗ m) ⊴ᵣ f.unmop)
    simp

theorem exists_orbit_probe (m : P) [Projective m] :
    ∃ (W : RightExactLinearFunctor k (P) (P)) (e : actionRight (A) m ⟶ actionRight (A) m ⋙ W.obj),
      IsRightExactProbe.{w,z} (actionRight (A) m) W e := by
  obtain ⟨X, hx, sx⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  obtain ⟨Y, hy, sy⟩ := FiniteAbelianCategory.exists_projective_separator (C := Dᴹᵒᵖ) k
  let := projective_translate X m
  let : Projective ((M.orbit m).obj.obj (X,Y)) := projective_translate Y (X ⊙ₗ m)
  exact (M.orbit m).exists_probe (Endomorphisms.generates k X sx) (Endomorphisms.generates k Y sy)

/-- The two lineators obtained by splitting the joint action. -/
def splitModule (U : ModuleFunctor (A) (P) (P)) : BimoduleFunctor C D (P) (P) :=
  BimoduleCategory.toBimodule
    (M.jointPresentation.split (ModuleFunctor.actionCrossing (A) (P) U))

theorem split_lineator (U : ModuleFunctor (A) (P) (P)) (X : C) (Y : Dᴹᵒᵖ) (m : P) :
    μₗ U.toFunctor (X,Y) m = μₗ (M.splitModule U).toFunctor X m ⊵ᵣ Y.unmop ≫
      μₗ (M.splitModule U).toFunctor Y (X ⊙ₗ m) := by
  let d := M.jointPresentation.split (ModuleFunctor.actionCrossing (A) (P) U)
  have h := congrArg (fun i => i.inv.unmop.app m) (d.ordered X Y)
  change ((𝟙 _ ≫ μₗ U.toFunctor (X,Y) m) ≫ U.toFunctor.map (𝟙 _)) =
    (((𝟙 _ ≫ (d.l X).inv.unmop.app m ⊵ᵣ Y.unmop) ≫ 𝟙 _) ≫
        (d.r Y).inv.unmop.app (X ⊙ₗ m)) ≫ 𝟙 _ at h
  simp only [Category.id_comp, Category.comp_id] at h
  rw [U.toFunctor.map_id, Category.comp_id] at h
  exact h

/-- The universal element after imposing both module structures. -/
theorem exists_bimodule_probe (m : P) [Projective m] :
    ∃ (W : BimoduleFunctor C D (P) (P)) (h : rightExactLinear k (P) (P) W.toFunctor)
      (f : m ⟶ W.toFunctor.obj m) (e : actionRight (A) m ⟶ actionRight (A) m ⋙ W.toFunctor),
      IsRightExactProbe.{w,z} (actionRight (A) m) ⟨W.toFunctor,h⟩ e ∧
      ∀ X Y, e.app (X,Y) = ((X ⊴ₗ f) ⊵ᵣ Y.unmop) ≫ μₗ W.toFunctor X m ⊵ᵣ Y.unmop ≫
        μₗ W.toFunctor Y (X ⊙ₗ m) := by
  let : RightRigidCategory (A) :=
    { rightDual := fun x => { rightDual := (x.1ᘁ,x.2ᘁ)
                              exact := DeligneTensorProduct.pairExactPairing x (x.1ᘁ,x.2ᘁ) } }
  obtain ⟨⟨W, hw⟩, e, h⟩ := M.exists_orbit_probe m
  obtain ⟨l, f, hf⟩ := h.exists_leftLinear M.jointBy
  let U : ModuleFunctor (A) (P) (P) := { toFunctor := W, linear := l }
  refine ⟨M.splitModule U, hw, f, e, h, fun X Y => ?_⟩
  exact (hf (X,Y)).trans (congrArg (_ ≫ ·) (M.split_lineator U X Y m))

end CatLib.FiniteBimoduleCategory
