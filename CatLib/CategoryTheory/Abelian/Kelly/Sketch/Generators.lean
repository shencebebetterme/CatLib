/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:42:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Closure
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono


/-! # The free models are a small strong generator of finite presentation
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

variable {I : Type u} (r : I → Relation X)

abbrev family := ObjectProperty.ofObj (free k r).obj

instance accessible : (models k r).ι.IsCardinalAccessible (ℵ₀ : Cardinal.{u}) := by
  apply MorphismProperty.isCardinalAccessible_ι_isLocal
  intro U V f hf
  cases hf with
  | mk i => exact ⟨source_finite k (r i), inferInstanceAs (IsFinitelyPresentable.{u}
      ((y k X).obj (r i).Q))⟩

instance (A : X) : IsFinitelyPresentable.{u} ((free k r).obj A) :=
  (adj k r).isCardinalPresentable_leftAdjoint_obj (ℵ₀ : Cardinal.{u}) ((y k X).obj A)

theorem finite_family : family k r ≤ isCardinalPresentable (Models k r) (ℵ₀ : Cardinal.{u}) := by
  rintro _ ⟨A⟩
  exact inferInstanceAs (IsFinitelyPresentable.{u} ((free k r).obj A))

theorem strong : (family k r).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro M N f g h
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun B => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    obtain ⟨b,rfl⟩ := (point k r B.unop M).surjective x
    exact (point_right k r f b).symm.trans
      ((congrArg (point k r B.unop N) (h _ (.mk _) b)).trans (point_right k r g b))
  · intro M N f _ h
    let U := (models k r).ι ⋙ (additiveLinear k X).ι
    suffices IsIso (U.map f) from isIso_of_reflects_iso f U
    suffices ∀ B, IsIso ((U.map f).app B) from NatIso.isIso_of_isIso_app _
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · intro x y e
      obtain ⟨b,rfl⟩ := (point k r B.unop M).surjective x
      obtain ⟨c,rfl⟩ := (point k r B.unop M).surjective y
      exact congrArg (point k r B.unop M) ((cancel_mono f).mp
        ((point k r B.unop N).injective
          ((point_right k r f b).trans (e.trans (point_right k r f c).symm))))
    · intro y
      obtain ⟨c,rfl⟩ := (point k r B.unop N).surjective y
      obtain ⟨b,hb⟩ := h _ (.mk B.unop) c
      exact ⟨point k r B.unop M b,(point_right k r f b).symm.trans
        (congrArg (point k r B.unop N) hb)⟩

/-- The ambient category of models is locally finitely presentable. -/
instance locally : IsLocallyFinitelyPresentable.{u} (Models k r) :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).mpr
    ⟨family k r,inferInstance,strong k r,finite_family k r⟩

/-- The finite colimit closure consists of exactly the finitely
presentable objects, including retracts. -/
theorem generated_iff (H : Models k r) :
    generated k r H ↔ IsFinitelyPresentable.{u} H := by
  have he := IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    (strong k r) (finite_family k r)
  exact Iff.of_eq (congrFun he.symm H)

/-- The inclusion of the finite closure is dense. -/
theorem dense : (generated k r).ι.IsDense :=
  (strong k r).isDense_colimitsCardinalClosure_ι (finite_family k r)

end CatLib.Kelly.Sketch
