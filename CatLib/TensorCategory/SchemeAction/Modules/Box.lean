/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:35:03 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Exterior
public import CatLib.TensorCategory.SchemeAction.Modules.Diagonal

/-! # Evaluating the exterior action on arbitrary modules over the product algebra -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

def box (A : FiniteModuleRep k (H ⊗[k] H)) (X Y : D) :
    Points A (independent (s.op X) (s.op Y)) := by
  let := s.finite
  exact points _ _

def boxIso {A : FiniteModuleRep k (H ⊗[k] H)} (P : Points A (independent (s.op X) (s.op Y))) :
    P.obj ≅ (s.box A X Y).obj where
  hom := (s.box A X Y).lift P.eval P.comm
  inv := P.lift (s.box A X Y).eval (s.box A X Y).comm
  hom_inv_id := by
    apply P.ext
    intro v
    rw [assoc,Points.lift_eval,Points.lift_eval,id_comp]
  inv_hom_id := by
    apply (s.box A X Y).ext
    intro v
    rw [assoc,Points.lift_eval,Points.lift_eval,id_comp]

@[reassoc] theorem boxIso_eval {A : FiniteModuleRep k (H ⊗[k] H)}
    (P : Points A (independent (s.op X) (s.op Y))) (v : A.V) :
    (s.boxIso P).hom ≫ (s.box A X Y).eval v = P.eval v :=
  (s.box A X Y).lift_eval P.eval P.comm v

abbrev pairIso (V W : FiniteModuleRep k H) (X Y : D) :
    s.act V X ⊗ s.act W Y ≅ (s.box (external V W) X Y).obj :=
  s.boxIso ((s.space V X).exterior (s.space W Y) (s.one X) (s.one Y))

@[reassoc] theorem pair_eval (v : V.V) (w : W.V) :
    (s.pairIso V W X Y).hom ≫ (s.box (external V W) X Y).eval (v ⊗ₜ[k] w) =
      s.ev V X v ⊗ₘ s.ev W Y w :=
  s.boxIso_eval ((s.space V X).exterior (s.space W Y) (s.one X) (s.one Y)) (v ⊗ₜ[k] w)

abbrev diagonalIso (V : FiniteModuleRep k H) (X Y : D) :
    letI := s.comm
    s.act V (X ⊗ Y) ≅ (s.box (alongDiagonal V) X Y).obj :=
  s.boxIso (s.onDiagonal V X Y)

@[reassoc] theorem diagonal_eval (v : V.V) :
    letI := s.comm
    (s.diagonalIso V X Y).hom ≫ (s.box (alongDiagonal V) X Y).eval v =
      s.ev V (X ⊗ Y) v ≫ δ (F) X Y :=
  s.boxIso_eval (s.onDiagonal V X Y) v

end Family
end SchemeAction
end CatLib