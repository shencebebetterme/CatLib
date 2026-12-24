/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:54:46 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.FaceSign

/-! # The nonhomogeneous complex of an additive monad

GHS Proposition 2.14, with the face order of Remark 4.4.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (T : Monad C) [T.toFunctor.Additive]
  (k : Type*) [CommRing k] [Linear k C] [T.toFunctor.Linear k]

local notation "S" => Adjunction.toMonad (Monad.adj T)
local notation "H" => Monad.comparison (Monad.adj T)
attribute [local instance] monadAdditive monadLinear

omit [Preadditive C] [T.toFunctor.Additive] [Linear k C] [T.toFunctor.Linear k] in
theorem return_action (X : T.Algebra) : ((H).obj X).a = X.a := by
  change T.map (𝟙 X.A) ≫ X.a = X.a
  rw [CategoryTheory.Functor.map_id, id_comp]

omit [Preadditive C] [T.toFunctor.Additive] [Linear k C] [T.toFunctor.Linear k] in
theorem return_mul (X : C) : (S).μ.app X = T.μ.app X :=
  return_action T (T.free.obj X)

omit [T.toFunctor.Additive] [Linear k C] [T.toFunctor.Linear k] in
theorem return_tail (X : T.Algebra) (n : ℕ) :
    MonadBar.tail (S) ((H).obj X) n = MonadBar.tail T X n := by
  induction n with
  | zero => exact return_action T X
  | succ n ih =>
    rw [MonadBar.tail_succ, MonadBar.tail_succ, return_mul, ih]
    rfl

def returnIso (X Y : T.Algebra) :
    MonadBar.complex (S) ((H).obj X) ((H).obj Y) k ≅ MonadBar.complex T X Y k :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change i+1 = j at h
    subst j
    simp only [MonadBar.complex, Iso.refl_hom, comp_id, id_comp, CochainComplex.of_d]
    ext f : 2
    symm
    change MonadBar.differential (S) ((H).obj X) ((H).obj Y) i f =
      MonadBar.differential T X Y i f
    unfold MonadBar.differential
    rw [return_action, return_tail]
    rfl)

/-- Removing the free factor, with the reversal of the alternating sum
absorbed by the signs in Remark 4.4. -/
def algebraIso (X Y : T.Algebra) :
    complex T.adj.counit X k Y ≅ MonadBar.complex T X Y k :=
  faceIso T.adj k X Y ≪≫ returnIso T k X Y

end CatLib.Bar
