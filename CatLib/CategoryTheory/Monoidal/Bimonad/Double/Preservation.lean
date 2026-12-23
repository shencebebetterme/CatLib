/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:35:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Transfer

/-! # Preservation of the centralizer universal property -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
open Bimonad MonadAlgebras
variable {T : Monad C} [IsBimonad T]

namespace Pair
variable {J : Type*} [Category* J] {A : J ⥤ C} {Q : J ⥤ T.Algebra} {N : C}

def push (p : Family A (Q ⋙ T.forget) N) : Family (A ⋙ T.toFunctor) (Q ⋙ T.forget) (T.obj N) where
  app M := T.map (p.app M) ≫ (rightOperator (Q.obj M) N).f
  naturality M L f := by
    change T.map (A.map f) ≫ T.map (p.app L) ≫ (rightOperator (Q.obj L) N).f =
      (_ ≫ _) ≫ (Q.map f).f ▷ T.obj N
    have n : T.map ((Q.map f).f ▷ N) ≫ (rightOperator (Q.obj L) N).f = (rightOperator (Q.obj M) N).f ≫ (Q.map f).f ▷ T.obj N :=
      (rightFamily T N).natural (Q.map f)
    rw [← T.map_comp_assoc,p.natural,T.map_comp,assoc,assoc]
    exact congrArg (T.map (p.app M) ≫ ·) n

variable [RigidCategory T.Algebra] {R : C ⥤ C} (a : T.toFunctor ⊣ R)

theorem transfer_family : Function.Bijective (fun p : Family A (Q ⋙ T.forget) (R.obj N) =>
    (push p).post (a.counit.app N)) := by
  constructor
  · intro p q e
    ext M
    apply (transfer_bijective a (Q.obj M) (A.obj M) N).injective
    simpa only [transfer,Family.post_app,push,assoc] using!
      congrArg (fun z : Family (A ⋙ T.toFunctor) (Q ⋙ T.forget) N => z.app M) e
  · intro q
    choose f h using fun M => (transfer_bijective a (Q.obj M) (A.obj M) N).surjective (q.app M)
    have n (M L : J) (g : M ⟶ L) : A.map g ≫ f L = f M ≫ (Q.map g).f ▷ R.obj N := by
      apply (transfer_bijective a (Q.obj L) (A.obj M) N).injective
      have d : T.map ((Q.map g).f ▷ R.obj N) ≫ (rightOperator (Q.obj L) (R.obj N)).f =
          (rightOperator (Q.obj M) (R.obj N)).f ≫ (Q.map g).f ▷ T.obj (R.obj N) := (rightFamily T _).natural (Q.map g)
      change T.map (_ ≫ _) ≫ _ ≫ _ = T.map (_ ≫ _) ≫ _ ≫ _
      rw [T.map_comp,T.map_comp,assoc,assoc,← assoc (T.map ((Q.map g).f ▷ _)) (rightOperator (Q.obj L) _).f,d,assoc,
        ← whisker_exchange]
      have eq : T.map (A.map g) ≫ q.app L = q.app M ≫ (Q.map g).f ▷ N := q.naturality g
      rw [← h M,← h L] at eq
      simpa only [transfer,assoc] using eq
    refine ⟨⟨f,n⟩,?_⟩
    ext M
    exact (assoc _ _ _).trans (h M)

variable [RightRigidCategory C]

def preserve (p : Universal A (Q ⋙ T.forget)) : Universal (A ⋙ T.toFunctor) (Q ⋙ T.forget) where
  obj := T.obj p.obj
  part := push p.part
  bij N := by
    let b := (adjointData T).2
    have h := (transfer_family (A := A) (Q := Q) (N := N) b).comp
      ((p.bij _).comp (b.homEquiv p.obj N).bijective)
    suffices ee : (push p.part).post (N := N) = fun f =>
        (push (p.part.post (b.homEquiv p.obj N f))).post (b.counit.app N) by rw [ee]; exact h
    funext f
    ext M
    let g := b.homEquiv p.obj N f
    change (T.map (p.part.app M) ≫ (rightOperator (Q.obj M) p.obj).f) ≫ (Q.obj M).A ◁ f =
      (T.map (p.part.app M ≫ (Q.obj M).A ◁ g) ≫ (rightOperator (Q.obj M) _).f) ≫ (Q.obj M).A ◁ b.counit.app N
    have e : T.map ((Q.obj M).A ◁ g) ≫ (rightOperator (Q.obj M) _).f = (rightOperator (Q.obj M) p.obj).f ≫ (Q.obj M).A ◁ T.map g :=
      (rightLift T (Q.obj M)).natural g
    have k : T.map g ≫ b.counit.app N = f := (b.homEquiv p.obj N).symm_apply_apply f
    rw [T.map_comp,assoc _ (T.map _),e,assoc,assoc,assoc,← whiskerLeft_comp,k]

end Pair

variable {A : T.Algebra ⥤ C} {N : C}

def push (p : Family A T.forget N) : Family (A ⋙ T.toFunctor) T.forget (T.obj N) :=
  Pair.push (Q := 𝟭 T.Algebra) p

variable [RigidCategory T.Algebra] {R : C ⥤ C} (a : T.toFunctor ⊣ R)

theorem transfer_family : Function.Bijective (fun p : Family A T.forget (R.obj N) =>
    (push p).post (a.counit.app N)) :=
  Pair.transfer_family (A := A) (Q := 𝟭 T.Algebra) (N := N) a

variable [RightRigidCategory C]

def preserve (p : Universal A T.forget) : Universal (A ⋙ T.toFunctor) T.forget :=
  Pair.preserve (Q := 𝟭 T.Algebra) p

end CatLib.HopfDouble
