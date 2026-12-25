/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:43:32 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Slices
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Elements
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Embedding
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Generators


/-! # The category of separately left exact linear presheaves
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (C D : Type u) [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasFiniteColimits C] [HasFiniteColimits D]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

variable {C D}

/-- Orthogonality to the two families means left exactness on both slices. -/
theorem models_iff_lex (H : Psh k (LinearTensorProduct k C D)) :
    models k (relations k C D) H ↔
    (∀ Y : D, PreservesFiniteLimits ((Prod.sectL C Y ⋙ exterior k C D).op ⋙ H.obj)) ∧
    (∀ X : C, PreservesFiniteLimits ((Prod.sectR X D ⋙ exterior k C D).op ⋙ H.obj)) := by
  have : H.obj.rightOp.Linear k :=
    ⟨fun f a => congrArg Quiver.Hom.op (H.obj.map_smul a f.op)⟩
  rw [local_iff,respects_iff]
  constructor
  · rintro ⟨l,r⟩
    constructor
    · intro Y
      let L := (Prod.sectL C Y ⋙ exterior k C D).op ⋙ H.obj
      have : PreservesFiniteColimits L.rightOp := (l Y).1
      exact preservesFiniteLimits_of_rightOp L
    · intro X
      let R := (Prod.sectR X D ⋙ exterior k C D).op ⋙ H.obj
      have : PreservesFiniteColimits R.rightOp := (r X).1
      exact preservesFiniteLimits_of_rightOp R
  · rintro ⟨l,r⟩
    constructor
    · intro Y
      let L := Prod.sectL C Y ⋙ exterior k C D
      exact ⟨preservesFiniteColimits_rightOp (L.op ⋙ H.obj),
        inferInstanceAs ((L ⋙ H.obj.rightOp).Linear k)⟩
    · intro X
      let R := Prod.sectR X D ⋙ exterior k C D
      exact ⟨preservesFiniteColimits_rightOp (R.op ⋙ H.obj),
        inferInstanceAs ((R ⋙ H.obj.rightOp).Linear k)⟩

variable (C D)

/-- The linear functor (5) on pairs. -/
abbrev χ := gen k (relations k C D)

/-- Remark 9, stated for the two slices of the linear tensor product. -/
theorem embedding_iff :
    (χ k C D).Full ∧ (χ k C D).Faithful ↔
      (∀ Y : D, PreservesFiniteColimits (Prod.sectL C Y ⋙ exterior k C D)) ∧
      (∀ X : C, PreservesFiniteColimits (Prod.sectR X D ⋙ exterior k C D)) := by
  rw [χ,gen_iff]
  constructor
  · intro h
    exact ⟨fun Y => (preserves_iff _).mpr (fun f => h (.inl (Arrow.mk f,Y))),
      fun X => (preserves_iff _).mpr (fun g => h (.inr (X,Arrow.mk g)))⟩
  · rintro ⟨l,r⟩ (⟨f,Y⟩|⟨X,g⟩)
    · exact (preserves_iff _).mp (l Y) f.hom
    · exact (preserves_iff _).mp (r X) g.hom

/-- Remark 10. -/
theorem finite_iff (H : Models k (relations k C D)) :
    generated k (relations k C D) H ↔ IsFinitelyPresentable.{u} H :=
  generated_iff k _ _

end CatLib.Kelly.Pairs
