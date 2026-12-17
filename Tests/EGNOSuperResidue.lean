/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:37:47 +08:00
-/
import CatLib.TensorCategory.Tannaka.SuperResidue

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.Tannaka

universe v w
variable (k : Type w) [Field k] [CharZero k] {A C : Type*}
    [Category* A] [Abelian A] [MonoidalCategory A] [BraidedCategory A]
    [Linear k A] [MonoidalPreadditive A] [RightRigidCategory A] [MultiringCategory k A]
    [Simple (𝟙_ A)] [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]

example (F : A ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    (nz : ¬ IsZero (𝟙_ C)) {L : C} (u : OddLine L)
    (seq : ∀ S : ShortComplex A, S.ShortExact → Nonempty (S.map F).Splitting)
    (obj : ∀ X, Nonempty (SuperFrame L (F.obj X))) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra k K) (G : A ⥤ ModuleCat.{v} K)
      (_ : G.Monoidal) (z : TensorAut G), IsSuperFiberFunctorOver k G z :=
  SuperFrame.Reduction.exists_superFiberFunctorOver k F nz u seq obj

#print axioms LineScalars.scalar_bijective
#print axioms LineScalars.coord_tensor
#print axioms UnitCharacter.exists_field
#print axioms UnitCharacter.value_tensor
#print axioms OddLine.square_assoc
#print axioms OddLine.mulIso_assoc
#print axioms OddLine.mulIso_braiding
#print axioms OddLine.cross_square
#print axioms OddLine.eval_comp
#print axioms OddLine.eval_tensor
#print axioms SuperFrame.ofIso
#print axioms SuperFrame.map_coords
#print axioms SuperFrame.map_comp
#print axioms SuperFrame.tensor
#print axioms SuperFrame.tensorEquiv_coords
#print axioms SuperFrame.unitEquiv_one
#print axioms SuperFrame.Reduction.functor
#print axioms SuperFrame.Reduction.monoidal
#print axioms SuperFrame.Reduction.splitting
#print axioms SuperFrame.Reduction.exact
#print axioms SuperFrame.Reduction.tensorFunctor
#print axioms SuperFrame.Reduction.involution
#print axioms SuperFrame.Reduction.involution_square
#print axioms SuperFrame.Reduction.braided
#print axioms SuperFrame.Reduction.superFiberFunctorOver
#print axioms SuperFrame.Reduction.exists_superFiberFunctorOver
#print axioms Tannaka.isSuperFiberFunctorOver_self_iff
