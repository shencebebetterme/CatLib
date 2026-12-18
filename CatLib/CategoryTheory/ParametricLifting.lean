/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:20:23 +08:00
-/
module

public import CatLib.CategoryTheory.MonadBinaryInverse
public import CatLib.CategoryTheory.MonadLifting

/-! # Binary antipodes for a family of adjunctions

We write naturality in the first argument and the evaluation and
coevaluation identities on the left mates. The lifting theorem supplies
the action on internal Homs without any choice of duals.
-/

@[expose] public section
namespace CatLib.MonadAlgebras
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C]
  {T : Monad C} {P : C ⥤ C ⥤ C} {K : C → C ⥤ C}

structure ParametricLifting (T : Monad C) (P : C ⥤ C ⥤ C) where
  lift (M : T.Algebra) : Lifting T T (P.obj M.A)
  natural {M N : T.Algebra} (f : M ⟶ N) (Y : C) :
    T.map ((P.map f.f).app Y) ≫ (lift N).cell.app Y =
      (lift M).cell.app Y ≫ (P.map f.f).app (T.obj Y)

namespace ParametricLifting
variable (p : ParametricLifting T P) (a : ∀ X, P.obj X ⊣ K X)

def family (Y : C) : CarrierMap T (P.flip.obj Y ⋙ T.toFunctor) (P.flip.obj (T.obj Y)) where
  app M := (p.lift M).cell.app Y
  natural f := p.natural f Y

def Invertible := ∀ M, IsIso (p.lift M).cell

def ClosedLift := ∀ M, ∃! w, (p.lift M).Paired (a M.A) w

theorem closed_iff : p.ClosedLift a ↔ p.Invertible :=
  forall_congr' fun M => (p.lift M).lift_iff (a M.A)

noncomputable def liftedAdjunction (h : p.Invertible) (M : T.Algebra) :
    (p.lift M).functor ⊣ (letI := h M; ((p.lift M).rightLift (a M.A)).functor) :=
  letI := h M
  ((p.lift M).paired_rightLift (a M.A)).adjunction

abbrev transpose (X : C) :
    (K (T.obj X) ⋙ T.toFunctor ⟶ T.toFunctor ⋙ K X) ≃
    (T.toFunctor ⋙ P.obj X ⟶ P.obj (T.obj X) ⋙ T.toFunctor) :=
  (mateEquiv (G := T.toFunctor) (H := T.toFunctor) (a (T.obj X)) (a X)).symm

@[ext]
structure BinaryAntipode where
  app (X : C) : K (T.obj X) ⋙ T.toFunctor ⟶ T.toFunctor ⋙ K X
  natural {X Z : C} (f : X ⟶ Z) (Y : C) :
    (P.map f).app (T.obj Y) ≫ (transpose a Z (app Z)).app Y =
      (transpose a X (app X)).app Y ≫ T.map ((P.map (T.map f)).app Y)
  evaluation (X Y : C) :
    (p.family Y).comparison X ≫ (transpose a (T.obj X) (app (T.obj X))).app Y ≫
      T.map ((P.map (T.μ.app X)).app Y) = T.map ((P.map (T.η.app X)).app Y)
  coevaluation (X Y : C) :
    (transpose a X (app X)).app Y ≫ (p.lift (T.free.obj X)).cell.app Y =
      (P.map (T.η.app X)).app (T.obj Y)

namespace BinaryAntipode
variable {p a} (s : p.BinaryAntipode a)

def binary (Y : C) : (p.family Y).Binary where
  app X := (transpose a X (s.app X)).app Y
  natural f := s.natural f Y
  evaluation X := s.evaluation X Y
  coevaluation X := s.coevaluation X Y

include s in
theorem invertible : p.Invertible := by
  intro M
  let _ (Y : C) : IsIso ((p.lift M).cell.app Y) := (s.binary Y).invertible M
  exact NatIso.isIso_of_isIso_app _

instance : Subsingleton (p.BinaryAntipode a) where
  allEq s t := by
    apply BinaryAntipode.ext
    funext X
    apply (transpose a X).injective
    ext Y
    exact congrArg (fun b : (p.family Y).Binary => b.app X) (Subsingleton.elim (s.binary Y) (t.binary Y))

end BinaryAntipode

variable (h : p.Invertible)

noncomputable def inverseFamily (Y : C) : (p.family Y).Binary :=
  let _ (M : T.Algebra) : IsIso ((p.family Y).app M) :=
    letI := h M
    inferInstanceAs (IsIso ((p.lift M).cell.app Y))
  (p.family Y).binary

noncomputable def inverseCell (X : C) :
    T.toFunctor ⋙ P.obj X ⟶ P.obj (T.obj X) ⋙ T.toFunctor where
  app Y := (p.inverseFamily h Y).app X
  naturality Y Z f := by
    have := h (T.free.obj X)
    apply (cancel_mono ((p.lift (T.free.obj X)).cell.app Z)).mp
    have b (W : C) : (p.inverseFamily h W).app X ≫ (p.lift (T.free.obj X)).cell.app W =
        (P.map (T.η.app X)).app (T.obj W) := (p.inverseFamily h W).coevaluation X
    erw [assoc,b,assoc,((p.lift (T.free.obj X)).cell).naturality f,← assoc,b]
    exact (P.map (T.η.app X)).naturality (T.map f)

noncomputable def antipode : p.BinaryAntipode a where
  app X := (transpose a X).symm (p.inverseCell h X)
  natural f Y := by
    simp only [Equiv.apply_symm_apply]
    exact (p.inverseFamily h Y).natural f
  evaluation X Y := by
    simp only [Equiv.apply_symm_apply]
    exact (p.inverseFamily h Y).evaluation X
  coevaluation X Y := by
    simp only [Equiv.apply_symm_apply]
    exact (p.inverseFamily h Y).coevaluation X

theorem antipode_iff : Nonempty (p.BinaryAntipode a) ↔ p.Invertible :=
  ⟨fun ⟨s⟩ => s.invertible,fun hi => ⟨p.antipode a hi⟩⟩

end ParametricLifting
end CatLib.MonadAlgebras
