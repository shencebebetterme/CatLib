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

variable {A : T.Algebra ⥤ C} {N X Y : C}

def push (p : Family A T.forget N) : Family (A ⋙ T.toFunctor) T.forget (T.obj N) where
  app M := T.map (p.app M) ≫ (rightOperator M N).f
  naturality M L f := by
    change T.map (A.map f) ≫ T.map (p.app L) ≫ (rightOperator L N).f =
      (_ ≫ _) ≫ f.f ▷ T.obj N
    have n : T.map (f.f ▷ N) ≫ (rightOperator L N).f = (rightOperator M N).f ≫ f.f ▷ T.obj N :=
      (rightFamily T N).natural f
    rw [← T.map_comp_assoc,p.natural,T.map_comp,assoc,assoc]
    exact congrArg (T.map (p.app M) ≫ ·) n

variable [RigidCategory T.Algebra] {R : C ⥤ C} (a : T.toFunctor ⊣ R)

theorem transfer_family : Function.Bijective (fun p : Family A T.forget (R.obj N) =>
    (push p).post (a.counit.app N)) := by
  constructor
  · intro p q e
    ext M
    apply (transfer_bijective a M (A.obj M) N).injective
    simpa only [transfer,Family.post_app,push,assoc] using!
      congrArg (fun z : Family (A ⋙ T.toFunctor) T.forget N => z.app M) e
  · intro q
    choose f h using fun M => (transfer_bijective a M (A.obj M) N).surjective (q.app M)
    have n (M L : T.Algebra) (g : M ⟶ L) : A.map g ≫ f L = f M ≫ g.f ▷ R.obj N := by
      apply (transfer_bijective a L (A.obj M) N).injective
      have d : T.map (g.f ▷ R.obj N) ≫ (rightOperator L (R.obj N)).f =
          (rightOperator M (R.obj N)).f ≫ g.f ▷ T.obj (R.obj N) := (rightFamily T _).natural g
      change T.map (_ ≫ _) ≫ _ ≫ _ = T.map (_ ≫ _) ≫ _ ≫ _
      rw [T.map_comp,T.map_comp,assoc,assoc,← assoc (T.map (g.f ▷ _)) (rightOperator L _).f,d,assoc,
        ← whisker_exchange]
      have eq : T.map (A.map g) ≫ q.app L = q.app M ≫ g.f ▷ N := q.naturality g
      rw [← h M,← h L] at eq
      simpa only [transfer,assoc] using eq
    refine ⟨⟨f,n⟩,?_⟩
    ext M
    exact (assoc _ _ _).trans (h M)

variable [RightRigidCategory C]

def preserve (p : Universal A T.forget) : Universal (A ⋙ T.toFunctor) T.forget where
  obj := T.obj p.obj
  part := push p.part
  bij N := by
    let b := (adjointData T).2
    have h := (transfer_family (A := A) (N := N) b).comp
      ((p.bij _).comp (b.homEquiv p.obj N).bijective)
    suffices ee : (push p.part).post (N := N) = fun f =>
        (push (p.part.post (b.homEquiv p.obj N f))).post (b.counit.app N) by rw [ee]; exact h
    funext f
    ext M
    let g := b.homEquiv p.obj N f
    change (T.map (p.part.app M) ≫ (rightOperator M p.obj).f) ≫ M.A ◁ f =
      (T.map (p.part.app M ≫ M.A ◁ g) ≫ (rightOperator M _).f) ≫ M.A ◁ b.counit.app N
    have e : T.map (M.A ◁ g) ≫ (rightOperator M _).f = (rightOperator M p.obj).f ≫ M.A ◁ T.map g :=
      (rightLift T M).natural g
    have k : T.map g ≫ b.counit.app N = f := (b.homEquiv p.obj N).symm_apply_apply f
    rw [T.map_comp,assoc _ (T.map _),e,assoc,assoc,assoc,← whiskerLeft_comp,k]

end CatLib.HopfDouble
