/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:41:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleProbe
public import CatLib.TensorCategory.Module.RightExactBimodule
public import CatLib.TensorCategory.Module.ActionProbeLinear
public import CatLib.TensorCategory.Module.FiniteBimoduleEvaluation

/-! # Universal families out of free right exact bimodule endofunctors

A bimodule transformation out of the probe is determined by a map on
the chosen generator. The underlying probe represents natural families
after right exact postcomposition, including functors to another category.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction jointAction
  DualModuleCategory.abelian RelativeCenter.imageLeftDual RelativeCenter.imageRightDual finiteEnd
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe u v w z
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    (M : FiniteBimoduleCategory.{z,w} k C D)

local notation "P" => M.carrier
local notation "A" => C × Dᴹᵒᵖ
local notation "B" => BimoduleFunctor C D (P) (P)

/-- A bimodule functor with its joint action. -/
def jointModule (U : B) : ModuleFunctor (A) (P) (P) :=
  (M.jointPresentation.merge (BimoduleCategory.ofBimodule U)).moduleFunctor

theorem jointModule_lineator (U : B) (X : C) (Y : Dᴹᵒᵖ) (m : P) :
    μₗ (M.jointModule U).toFunctor (X,Y) m =
      μₗ U.toFunctor X m ⊵ᵣ Y.unmop ≫ μₗ U.toFunctor Y (X ⊙ₗ m) := by
  change (𝟙 _ ≫ ((((𝟙 _ ≫ μₗ U.toFunctor X m ⊵ᵣ Y.unmop) ≫ 𝟙 _) ≫
      μₗ U.toFunctor Y (X ⊙ₗ m)) ≫ 𝟙 _)) ≫ U.toFunctor.map (𝟙 _) = _
  rw [U.toFunctor.map_id]
  simp only [Category.id_comp, Category.comp_id]

theorem jointModule_comm (U V : B) (f : U.toFunctor ⟶ V.toFunctor) :
    IsModuleNatTrans (A) (show (M.jointModule U).toFunctor ⟶ (M.jointModule V).toFunctor from f) ↔
      IsModuleNatTrans C f ∧ IsModuleNatTrans Dᴹᵒᵖ f := by
  let p := M.jointPresentation
  let a := p.merge (BimoduleCategory.ofBimodule U)
  let b := p.merge (BimoduleCategory.ofBimodule V)
  refine (RelativeHalfBraiding.comm_iff_module a b f).symm.trans ?_
  rw [p.comm_iff, p.split_merge, p.split_merge]
  unfold BimoduleCategory.ofBimodule
  simp only [PairInterchange.Crossing.ofFactors_left, PairInterchange.Crossing.ofFactors_right]
  exact and_congr
    (RelativeHalfBraiding.comm_iff_module (ModuleFunctor.actionCrossing C (P) U.toModuleFunctor)
      (ModuleFunctor.actionCrossing C (P) V.toModuleFunctor) f)
    (RelativeHalfBraiding.comm_iff_module (ModuleFunctor.actionCrossing Dᴹᵒᵖ (P) U.asRight)
      (ModuleFunctor.actionCrossing Dᴹᵒᵖ (P) V.asRight) f)

variable {M} {m : M.carrier} (W : M.endCat)

/-- The universal map and all its translates by the two outer categories. -/
def translates (f : m ⟶ (M.eval m).obj W) : actionRight (A) m ⟶ actionRight (A) m ⋙ M.underlying.obj W := by
  exact ModuleFunctor.translates (C := (A)) (M.jointModule (M.endEmbedding.obj W).unmop) (m₀ := m) f

variable (f : m ⟶ (M.eval m).obj W)
theorem translates_app (X : C) (Y : Dᴹᵒᵖ) :
    (translates W f).app (X,Y) = ((X ⊴ₗ f) ⊵ᵣ Y.unmop) ≫
      μₗ (M.endEmbedding.obj W).unmop.toFunctor X m ⊵ᵣ Y.unmop ≫
      μₗ (M.endEmbedding.obj W).unmop.toFunctor Y (X ⊙ₗ m) := by
  exact congrArg (_ ≫ ·) (M.jointModule_lineator (M.endEmbedding.obj W).unmop X Y m)

/-- A probe for all the translates of m. -/
def IsFreeEnd : Prop :=
  IsRightExactProbe.{w,z} (actionRight (A) m) ⟨M.underlying.obj W, M.underlying_rightExact W⟩
    (translates W f)

theorem exists_freeEnd (M : FiniteBimoduleCategory.{z,w} k C D) (m : M.carrier) [Projective m] :
    ∃ (W : M.endCat) (f : m ⟶ (M.eval m).obj W), IsFreeEnd W f := by
  obtain ⟨V, hv, f, e, h, eq⟩ := M.exists_bimodule_probe m
  let W := M.liftBimodule V hv
  refine ⟨W, f, ?_⟩
  have z : translates W (m := m) f = e := by
    ext ⟨X,Y⟩
    rw [translates_app, eq]
    rfl
  unfold IsFreeEnd
  rw [z]
  exact @h

variable {W f}

/-- Evaluation at the universal map classifies bimodule transformations. -/
theorem IsFreeEnd.bijective (h : IsFreeEnd W f) (Y : M.endCat) :
    Function.Bijective (fun g : W ⟶ Y => f ≫ (M.eval m).map g) := by
  let U := (M.endEmbedding.obj W).unmop
  let V := (M.endEmbedding.obj Y).unmop
  let E := M.jointModule U
  let H := M.jointModule V
  have h' : IsRightExactProbe.{w,z} (actionRight (A) m)
      ⟨E.toFunctor,M.underlying_rightExact W⟩ (E.translates (m₀ := m) f) := @h
  have q (t : m ⟶ H.toFunctor.obj m) :
      ∃! η : E.toFunctor ⟶ H.toFunctor, IsModuleNatTrans (A) η ∧ f ≫ η.app m = t :=
    h'.existsUnique_linear (W := E.toFunctor) (u₁ := f) (fun _ => rfl) M.jointBy H.toFunctor
      (M.underlying_rightExact Y) t
  have comm (g : W ⟶ Y) :
      IsModuleNatTrans (A) (show E.toFunctor ⟶ H.toFunctor from M.underlying.map g) :=
    (M.jointModule_comm U V _).mpr
      ⟨(M.endEmbedding.map g).unmop.left, (M.endEmbedding.map g).unmop.right⟩
  constructor
  · intro g j eq
    apply M.endEmbedding.map_injective
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    exact (q (f ≫ (M.eval m).map j)).unique ⟨comm g, eq⟩ ⟨comm j, rfl⟩
  · intro t
    obtain ⟨η, ⟨hη, hη'⟩, -⟩ := q t
    obtain ⟨l,r⟩ := (M.jointModule_comm U V η).mp hη
    let a : U ⟶ V := ⟨η,l,r⟩
    obtain ⟨g,hg⟩ := M.endEmbedding.map_surjective a.mop
    refine ⟨g, ?_⟩
    change f ≫ (M.endEmbedding.map g).unmop.hom.app m = t
    rw [hg]
    exact hη'

end CatLib.FiniteBimoduleCategory
