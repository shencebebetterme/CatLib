/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:55:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Exactness
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Recovery

/-! # Exactness of the cofree Hopf adjunction in Theorem 6.14 -/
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

omit [MonoidalCategory D] in
theorem coalgebra_coequalizers (T : Comonad D) [HasReflexiveCoequalizers D] :
    HasReflexiveCoequalizers T.Coalgebra where
  has_coeq _ _ f g _ := by
    let K := parallelPair f g ⋙ T.forget
    have := map_reflexive T.forget f g
    have : HasColimit (parallelPair (K.map .left) (K.map .right)) :=
      HasReflexiveCoequalizers.has_coeq (T.forget.map f) (T.forget.map g)
    have : HasColimit K := hasColimit_of_iso (diagramIsoParallelPair K)
    exact hasColimit_of_created _ T.forget

variable {H : D} [ComonObj H] {b : LaxCentralCoalgebra H} (p : Central H b)

def cotensor (p : Central H b) : Cotensor H := by
  have := p.base.eq
  exact Cotensor.ofCoreflexive b p.comm p.base.left p.base.right

local notation "T" => tensorComonad H

theorem comodule_base :
    letI := (cotensor p).monoidal
    Base (Comodule H) := by
  have := p.base.eq
  have := p.base.coeq
  have h : PreservesCoreflexive ((T) : D ⥤ D) := p.base.left H
  let := (cotensor p).monoidal
  exact ⟨h.coalgebras,coalgebra_coequalizers (T),
    (cotensor p).preservesLeft p.base.left,
    (cotensor p).preservesRight p.base.left p.base.right⟩

/-- Theorem 6.14, (C) to (B). -/
theorem cofree :
    letI := (cotensor p).monoidal
    letI := (cotensor p).forgetOplax
    B (T).adj := by
  let S := cotensor p
  let := S.monoidal
  let := S.forgetOplax
  have := p.base.eq
  have h : PreservesCoreflexive ((T) : D ⥤ D) := p.base.left H
  have : ((T).cofree ⋙ (T).forget).ReflectsIsomorphisms := p.conservative
  have : ∀ X, IsIso (S.r.s X) := p.crossing
  refine ⟨comodule_base p,p.base,S.left_hopf,fun X M => S.right_hopf M X,
    inferInstance,reflectsIsomorphisms_of_comp (T).cofree (T).forget,h.forget,?_⟩
  intro M N f g _
  have : PreservesColimit (parallelPair f g) ((T).cofree ⋙ (T).forget) := p.coeq f g
  exact preservesColimit_of_reflects_of_preserves (T).cofree (T).forget

end CatLib.Bimonad.Exactness
