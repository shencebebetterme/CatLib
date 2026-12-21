/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:55:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Exactness

/-! # Exactness of the free Hopf adjunction in Theorem 6.14 -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Exactness
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
open Induced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C}

variable (T : Monad C) [IsBimonad T]

omit [MonoidalCategory C] [IsBimonad T] in
theorem algebra_equalizers [HasCoreflexiveEqualizers C] :
    HasCoreflexiveEqualizers T.Algebra where
  has_eq _ _ f g _ := by
    let K := parallelPair f g ⋙ T.forget
    have := map_coreflexive T.forget f g
    have : HasLimit (parallelPair (K.map .left) (K.map .right)) :=
      HasCoreflexiveEqualizers.has_eq (T.forget.map f) (T.forget.map g)
    have : HasLimit K := hasLimit_of_iso (diagramIsoParallelPair K).symm
    exact hasLimit_of_created _ T.forget

theorem algebra_base (p : A T) : Base T.Algebra := by
  have := p.base.eq
  have := p.base.coeq
  have h : PreservesReflexive (T : C ⥤ C) := p.coeq
  have q : PreservesCoreflexive T.forget := fun _ _ => by infer_instance
  refine ⟨algebra_equalizers T,h.algebras,?_,?_⟩
  · intro X M N f g _
    have : PreservesLimit (parallelPair f g) (tensorLeft X ⋙ T.forget) :=
      PreservesCoreflexive.comp q (p.base.left X.A) f g
    exact preservesLimit_of_reflects_of_preserves (tensorLeft X) T.forget
  · intro X M N f g _
    have : PreservesLimit (parallelPair f g) (tensorRight X ⋙ T.forget) :=
      PreservesCoreflexive.comp q (p.base.right X.A) f g
    exact preservesLimit_of_reflects_of_preserves (tensorRight X) T.forget

/-- Theorem 6.14, (A) to (B). -/
theorem free (p : A T) : B T.adj := by
  have := p.base.coeq
  have h : PreservesReflexive (T : C ⥤ C) := p.coeq
  have : (T.free ⋙ T.forget).ReflectsIsomorphisms := p.conservative
  obtain ⟨hl,hr⟩ := (Adjunction.hopf_iff T).mp ⟨p.left,p.right⟩
  exact ⟨p.base,algebra_base T p,hl,hr,reflectsIsomorphisms_of_comp T.free T.forget,
    inferInstance,preserves_free T p.eq,h.forget⟩

end CatLib.Bimonad.Exactness
