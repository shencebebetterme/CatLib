/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:48:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.ColimitCreation
public import CatLib.FusionCategory.Center.Linear
public import CatLib.TensorCategory.Module.Dual.RexDense
public import CatLib.TensorCategory.RigidBilinear

/-! # Right exact descent to a nonrigid Drinfeld center

Tensor preservation of finite colimits suffices to compute these colimits
in the center. For a right exact dense functor, fullness of precomposition
passes from the base to the center by testing centrality on epimorphic covers.
-/
@[expose] public section
noncomputable section

namespace CatLib.TensorCategory
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe v u v₁ u₁
variable {k : Type*} [Field k]
section Base
variable
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]

/-- The scalar compatibility implicit in separate linearity. -/
theorem monoidalLinear_of_isRightExactBilinear [MonoidalPreadditive M]
    (h : IsRightExactBilinear k (curriedTensor M)) : MonoidalLinear k M where
  whiskerLeft_smul X {Y Z} r f := by
    have := (h.1 X).2.1
    exact ((curriedTensor M).obj X).map_smul r f
  smul_whiskerRight r {Y Z} f X := by
    have := (h.2 X).2.1
    exact ((curriedTensor M).flip.obj X).map_smul r f

/-- Forgetting from the center creates finite colimits, and tensoring
central objects preserves them on both sides. -/
theorem finiteColimits_center [HasFiniteColimits M]
    (h : IsRightExactBilinear k (curriedTensor M)) :
    HasFiniteColimits (CategoryTheory.Center M) ∧
      PreservesFiniteColimits (CategoryTheory.Center.forget M) ∧
      ReflectsFiniteColimits (CategoryTheory.Center.forget M) ∧
      ∀ X : CategoryTheory.Center M, PreservesFiniteColimits (tensorLeft X) ∧
        PreservesFiniteColimits (tensorRight X) := by
  have : ∀ X : M, PreservesFiniteColimits (tensorLeft X) := fun X => (h.1 X).2.2
  have : ∀ X : M, PreservesFiniteColimits (tensorRight X) := fun X => (h.2 X).2.2
  let : ∀ (J : Type) [SmallCategory J] [FinCategory J],
      CreatesColimitsOfShape J (CategoryTheory.Center.forget M) :=
    fun _ _ _ => CategoryTheory.Center.TensorColimits.createsShape
  refine ⟨⟨fun _ _ _ => CategoryTheory.Center.TensorColimits.hasShape⟩,
    ⟨fun _ _ _ => inferInstance⟩, { reflects := fun _ _ _ => inferInstance }, fun X =>
    ⟨⟨fun _ _ _ => CategoryTheory.Center.TensorColimits.left X⟩,
      ⟨fun _ _ _ => CategoryTheory.Center.TensorColimits.right X⟩⟩⟩

variable [MonoidalPreadditive M] [MonoidalLinear k M]
open CategoryTheory.Center

theorem isRightExactBilinear_center [HasFiniteColimits M]
    (h : IsRightExactBilinear k (curriedTensor M)) :
    IsRightExactBilinear k (curriedTensor (CategoryTheory.Center M)) :=
  ⟨fun X => ⟨inferInstance, inferInstance, ((finiteColimits_center h).2.2.2 X).1⟩,
   fun X => ⟨inferInstance, inferInstance, ((finiteColimits_center h).2.2.2 X).2⟩⟩

end Base

open CategoryTheory.Center
variable {M : Type (v+1)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
    [MonoidalPreadditive M] [MonoidalLinear k M]
    {P : Type (v+1)} [Category.{v} P] [Preadditive P] [Linear k P]
    {X : Type u₁} [Category.{v₁} X] {U : X ⥤ P}

/-- To show that a natural family is central it suffices to test it on
generators. -/
theorem IsRexDense.full_center (hU : IsRexDense k U)
    (ab : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    (h : IsRightExactBilinear k (curriedTensor M)) :
    IsRexFull k U (CategoryTheory.Center M) := by
  have : HasFiniteColimits M := by obtain ⟨a, rfl⟩ := ab; infer_instance
  have hforget : IsRightExactLinear k (CategoryTheory.Center.forget M) :=
    ⟨inferInstance, inferInstance, (finiteColimits_center h).2.1⟩
  intro F G hF hG τ
  obtain ⟨s, hs⟩ := hU.full ab (hF.comp hforget) (hG.comp hforget)
    (Functor.whiskerRight τ (CategoryTheory.Center.forget M))
  have comm (Y : P) (V : M) : s.app Y ▷ V ≫ ((G.obj Y).2.β V).hom =
      ((F.obj Y).2.β V).hom ≫ V ◁ s.app Y := by
    obtain ⟨x, p, hp⟩ := hU.1 Y
    have := ((hF.comp hforget).comp (h.2 V)).preservesEpimorphisms
    have : Epi ((F.map p).f ▷ V) :=
      ((F ⋙ CategoryTheory.Center.forget M) ⋙ tensorRight V).map_epi p
    have n : (F.map p).f ≫ s.app Y = s.app (U.obj x) ≫ (G.map p).f := s.naturality p
    have c : s.app (U.obj x) ▷ V ≫ ((G.obj (U.obj x)).2.β V).hom =
        ((F.obj (U.obj x)).2.β V).hom ≫ V ◁ s.app (U.obj x) := by
      rw [hs]
      exact (τ.app x).comm V
    rw [← cancel_epi ((F.map p).f ▷ V), ← comp_whiskerRight_assoc, n,
      comp_whiskerRight_assoc, (G.map p).comm, reassoc_of% c,
      reassoc_of% ((F.map p).comm V), ← whiskerLeft_comp, ← n, whiskerLeft_comp]
  exact ⟨{ app := fun Y => ⟨s.app Y, comm Y⟩
           naturality := fun _ _ p => CategoryTheory.Center.ext _ _ (s.naturality p) },
    fun x => CategoryTheory.Center.ext _ _ (hs x)⟩

end CatLib.TensorCategory
