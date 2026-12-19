/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:22:57 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.DeligneFaithful
public import CatLib.TensorCategory.RelativeSequence.RegularObstruction

public import CatLib.TensorCategory.RelativeSequence.Translation

/-! # Faithfulness of the action out of an ordinary Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ActionObstruction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
open FiniteTensorCategory
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] [IsAlgClosed k] {M D P : Type*}
    [Category.{v} M] [Category.{v} D] [Category.{v} P]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [FusionCategory k D] [Abelian P] [Linear k P] [FiniteAbelianCategory k P]
    [MonoidalLeftAction D M] [LinearModuleCategory D M k]
    (S : DeligneTensorProduct.{v,v+1} k M D P)
    (ss : ∀ m : M, IsFiniteSemisimple m)

omit [IsAlgClosed k] [FiniteAbelianCategory k M] in
/-- At every simple pair the action of a fusion category is nonzero.
This tests the action on the ordinary Deligne product, before any balancing. -/
theorem action_nonzero (m : M) [Simple m] (d : D) [Simple d] : ¬ IsZero (d ⊙ₗ m) := by
  let := FusionCategory.simpleUnit (C := D) k
  exact fun z => Simple.not_isZero d
    (actionRight_detects_zero (C := D) m (Simple.not_isZero m) d z)

include ss in
/-- A functor with the values of the action on pairs must be faithful.
The test uses only the objectwise comparison. -/
theorem action_faithful (G : P ⥤ M) [G.Additive]
    (h : ∀ (m : M) (d : D), Nonempty (G.obj (S.tensor.obj.obj (m,d)) ≅
      (d ⊙ₗ m))) : G.Faithful := by
  apply S.faithful_on_pairs ss (IsMultifusionCategory.semisimple (k := k))
  intro i j z
  exact action_nonzero (k := k) i.rep j.rep (z.of_iso (h _ _).some.symm)


variable {C Q W : Type*} [Category.{v} C] [Category.{v} Q] [Category.{v} W]
    [FusionCategory k C]
    [Abelian Q] [Linear k Q] [FiniteAbelianCategory k Q]
    [Abelian W] [Linear k W]
    (U : DeligneTensorProduct.{v,v+1} k C P Q) (T : DeligneTensorProduct.{v,v+1} k C M W)

include ss in
/-- Tensoring the action with the identity of C is still faithful.
This applies to the two actions in the printed displays, including
the version on the opposite module category. -/
theorem exterior_action_faithful (G : Q ⥤ W) [G.Additive]
    (h : ∀ (c : C) (m : M) (d : D),
      Nonempty (G.obj (U.tensor.obj.obj (c,S.tensor.obj.obj (m,d))) ≅
        T.tensor.obj.obj (c,d ⊙ₗ m))) : G.Faithful := by
  have ds := IsMultifusionCategory.semisimple (C := D) (k := k)
  apply U.faithful_on_pairs (IsMultifusionCategory.semisimple (k := k)) (S.target_semisimple ss ds)
  intro c p z
  obtain ⟨m,d,⟨e⟩⟩ := S.exists_iso_simpleExterior ss ds p.rep
  let u := (G.mapIso ((Prod.sectR c.rep P ⋙ U.tensor.obj).mapIso e)).symm ≪≫
    (h c.rep m.rep d.rep).some
  let V := Prod.sectL M c.rep ⋙ T.swap.tensor.obj
  let : V.Faithful := (exterior_embedding T.swap c.rep).faithful
  let : V.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.swap.tensor.property.1 c.rep).1
  apply action_nonzero (k := k) m.rep d.rep
  apply (IsZero.iff_id_eq_zero _).mpr
  apply V.map_injective
  rw [V.map_id,V.map_zero]
  exact (z.of_iso u.symm).eq_zero_of_src _

end CatLib.RelativeSequence.ActionObstruction
