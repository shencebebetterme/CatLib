/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:23:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Yoneda
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
public import Mathlib.CategoryTheory.Presentable.Limits


/-! # Adjoining a specified set of cokernel relations

Both ends of every relation map in the linear presheaf category are
finitely presentable. Orthogonal reflection therefore applies to the
whole small family.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

open Cardinal
attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A pair of composable arrows to be made a cokernel diagram. -/
structure Relation (X : Type u) [SmallCategory X] [Preadditive X] where
  A : X
  B : X
  Q : X
  f : A ⟶ B
  p : B ⟶ Q
  w : f ≫ p = 0

variable {I : Type u}

/-- A model of the specified cokernels in E. -/
def Respects (r : I → Relation X) (G : X ⥤ E) : Prop :=
  ∀ (i : I) (Z : E) (a : G.obj (r i).B ⟶ Z), G.map (r i).f ≫ a = 0 →
    ∃! b : G.obj (r i).Q ⟶ Z, G.map (r i).p ≫ b = a

variable (s : Relation X)

def relationMap : cokernel ((y k X).map s.f) ⟶ (y k X).obj s.Q :=
  cokernel.desc _ ((y k X).map s.p) (by rw [← Functor.map_comp,s.w,Functor.map_zero])

@[reassoc]
theorem relationMap_π :
    cokernel.π ((y k X).map s.f) ≫ relationMap k s = (y k X).map s.p :=
  cokernel.π_desc _ _ _

theorem source_finite :
    IsFinitelyPresentable.{u} (cokernel ((y k X).map s.f)) := by
  let f := (y k X).map s.f
  have (j : WalkingParallelPair) :
      IsCardinalPresentable ((parallelPair f 0).obj j) (ℵ₀ : Cardinal.{u}) := by
    cases j
    · exact inferInstanceAs (IsFinitelyPresentable.{u} ((y k X).obj s.A))
    · exact inferInstanceAs (IsFinitelyPresentable.{u} ((y k X).obj s.B))
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit (parallelPair f 0)) ℵ₀
    ((hasCardinalLT_aleph0_iff _).mpr inferInstance)

variable (r : I → Relation X)

/-- Local presheaves are those with unique lifts against every relation map. -/
abbrev models : ObjectProperty (Psh k X) :=
  (MorphismProperty.ofHoms (fun i => relationMap k (r i))).isLocal

abbrev Models := (models k r).FullSubcategory

theorem rightAdjoint : (models k r).ι.IsRightAdjoint := by
  apply MorphismProperty.isRightAdjoint_ι_isLocal _ (ℵ₀ : Cardinal.{u})
  intro U V f hf
  cases hf with
  | mk i => exact ⟨source_finite k (r i), inferInstanceAs (IsFinitelyPresentable.{u}
      ((y k X).obj (r i).Q))⟩

/-- The same condition viewed on arrows out of representables. -/
theorem models_iff (H : Psh k X) : models k r H ↔
    ∀ (i : I) (a : (y k X).obj (r i).B ⟶ H), (y k X).map (r i).f ≫ a = 0 →
      ∃! b : (y k X).obj (r i).Q ⟶ H, (y k X).map (r i).p ≫ b = a := by
  constructor
  · intro h i a ha
    have h' := h (relationMap k (r i)) (.mk i)
    obtain ⟨b,hb⟩ := h'.2 (cokernel.desc _ a ha)
    change relationMap k (r i) ≫ b = _ at hb
    refine ⟨b,?_,fun c hc => h'.1 ?_⟩
    · dsimp only
      rw [← relationMap_π_assoc, hb, cokernel.π_desc]
    · change relationMap k (r i) ≫ c = _
      apply (cancel_epi (cokernel.π ((y k X).map (r i).f))).mp
      rw [relationMap_π_assoc,relationMap_π_assoc,hc,← relationMap_π_assoc,hb,cokernel.π_desc]
  · intro h U V f hf
    cases hf with
    | mk i =>
      constructor
      · intro b c e
        apply (h i ((y k X).map (r i).p ≫ b)
          (by rw [← assoc,← Functor.map_comp,(r i).w,Functor.map_zero,zero_comp])).unique rfl
        change relationMap k (r i) ≫ b = relationMap k (r i) ≫ c at e
        rw [← relationMap_π_assoc,← relationMap_π_assoc,e]
      · intro a
        obtain ⟨b,hb,_⟩ := h i (cokernel.π _ ≫ a) (by rw [cokernel.condition_assoc,zero_comp])
        refine ⟨b,?_⟩
        apply (cancel_epi (cokernel.π ((y k X).map (r i).f))).mp
        exact (relationMap_π_assoc k (r i) b).trans hb

end CatLib.Kelly.Sketch
