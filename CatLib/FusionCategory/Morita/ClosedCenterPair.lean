/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:07:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.Unreverse
public import CatLib.FusionCategory.Morita.BimoduleEnveloping

/-! # Closed pairs of central functors

The two centers act through the reversed left braiding and the
original right one. Closedness is the Deligne product property.
Equivalences may change the receiving multifusion category, but must
respect the central functor including its half-braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open FusionCenter TensorCategory MonoidallyIsomorphic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 3072
set_option maxRecDepth 4400
universe v
variable (k : Type*) [Field k] (C D : Type v) [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D]

/-- A closed multifusion bimodule over the centers of `C` and `D`.
The tensor functor on pure pairs exhibits the target center as the
Deligne product of the two centers. -/
structure ClosedCenterPair where
  target : Type v
  [category : Category.{v} target]
  [multifusion : MultifusionCategory k target]
  functor : Center C × Center D ⥤ Center target
  [monoidal : functor.Monoidal]
  closed : IsDeligneProduct k functor
  braided : letI := reverseBraiding (Center C)
            IsProdBraided functor

attribute [instance] ClosedCenterPair.category ClosedCenterPair.multifusion
  ClosedCenterPair.monoidal

namespace ClosedCenterPair

section
variable {k C D} (P Q R : ClosedCenterPair k C D)

/-- Change of the receiving category by a linear tensor equivalence. -/
def IsEquivalent : Prop :=
  ∃ (F : P.target ⥤ Q.target) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k)
    (_ : F.IsEquivalence), MonoidallyIsomorphic Q.functor (P.functor ⋙ mapEquivalence F)

@[refl] theorem IsEquivalent.refl : P.IsEquivalent P := by
  exact ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance,
    (((mapEquivalence_identity P.target).whiskerLeft P.functor).trans
      (MonoidallyIsomorphic.rightUnitor _)).symm⟩

variable {P Q R}

@[trans] theorem IsEquivalent.trans (h : P.IsEquivalent Q) (i : Q.IsEquivalent R) :
    P.IsEquivalent R := by
  obtain ⟨F, _, _, _, _, e⟩ := h
  obtain ⟨G, _, _, _, _, t⟩ := i
  have u : MonoidallyIsomorphic (mapEquivalence F ⋙ mapEquivalence G) (mapEquivalence (F ⋙ G)) :=
    ⟨mapEquivalenceComp F G,inferInstance⟩
  exact ⟨F ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance,
    t.trans <| (e.whiskerRight _).trans <| (assoc _ _ _).trans (u.whiskerLeft _)⟩

@[symm] theorem IsEquivalent.symm (h : P.IsEquivalent Q) : Q.IsEquivalent P := by
  obtain ⟨F, _, _, _, _, e⟩ := h
  let : F.asEquivalence.functor.Monoidal := show F.Monoidal from inferInstance
  let : F.asEquivalence.functor.Additive := show F.Additive from inferInstance
  let : F.asEquivalence.functor.Linear k := show F.Linear k from inferInstance
  let := F.asEquivalence.inverseMonoidal
  let G := F.asEquivalence.inverse
  have u : MonoidallyIsomorphic (mapEquivalence F ⋙ mapEquivalence G) (mapEquivalence (F ⋙ G)) :=
    ⟨mapEquivalenceComp F G,inferInstance⟩
  have w : MonoidallyIsomorphic (mapEquivalence (𝟭 P.target)) (mapEquivalence (F ⋙ G)) :=
    ⟨mapEquivalenceIso F.asEquivalence.unitIso, inferInstance⟩
  have t := (u.trans w.symm).trans (mapEquivalence_identity P.target)
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
    ((e.whiskerRight _).trans <| (assoc _ _ _).trans <|
      (t.whiskerLeft _).trans (MonoidallyIsomorphic.rightUnitor _)).symm⟩

end

instance setoid : Setoid (ClosedCenterPair k C D) where
  r := IsEquivalent
  iseqv := ⟨IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩

/-- Equivalence classes of closed multifusion bimodules over the two centers. -/
abbrev Classes := Quotient (setoid k C D)

variable {k C D}
def classOf (P : ClosedCenterPair k C D) : Classes k C D := Quotient.mk _ P

theorem classOf_eq_iff (P Q : ClosedCenterPair k C D) :
    P.classOf = Q.classOf ↔ P.IsEquivalent Q := Quotient.eq

end ClosedCenterPair
end CatLib
