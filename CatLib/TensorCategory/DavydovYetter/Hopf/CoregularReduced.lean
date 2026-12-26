/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:26:49 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Hochschild
public import CatLib.TensorCategory.DavydovYetter.Hopf.Reduced
public import CatLib.TensorCategory.DavydovYetter.Hopf.CoadjointFamily

/-! # The H-intertwiner complex in GHS Lemma 4.13
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
local notation "B" => reconstructed k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "C" => FiniteModuleRep k H
local notation "Y₀" => FiniteModuleRep k (reconstructed k H)
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "j₀" => ofReverse k H
local notation "Z" => CategoryTheory.Functor.obj (HopfDouble.Relative.free (T))
local notation "c" => coadjointIso k H
local notation "T₀" => HopfDouble.Relative.monad (T)
local notation "res" => CategoryTheory.Functor.obj (V)
local notation "E₀" => centralModuleFunctor k H
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "P" => MonadBar.term (T₀)
open AugmentedHochschild
local notation "L" => fun X => Monad.Algebra.A (CategoryTheory.Functor.obj (E₀) X)
local notation "t" => fun X => MonadBar.tail (T₀) (CategoryTheory.Functor.obj (E₀) X)
local notation "w₀" => fun X => word k H (L X)
local notation "D" => Module.Dual k H
local notation "K" => 𝟙_ (RelativeCenter (𝟭 (FiniteModuleRep k H)))
local notation "Q" => coregularCoefficient k H
local notation "F" => CategoryTheory.Equivalence.functor (doubleEquivalence k H)
local notation "X" => CategoryTheory.Functor.obj (F) (K)
local notation "X'" => CategoryTheory.Functor.obj (F) (Q)
local notation "ε₀" => Bialgebra.counitAlgHom k (ReverseDual k H)
local notation "R" => Monad.comparison (HopfDouble.Relative.adjunction (T))

attribute [local instance] hopfCop dualHopfAlgebra

/-- The Hochschild complex of the opposite dual is isomorphic to the
reduced complex with the two specific coefficients of GHS §4.3. -/
def hochschildReducedIso :
    AugmentedHochschild.complex k (A) (ε₀) ≅ doubleComplex k H X X' :=
  hochschildCoregularIso k H ≪≫
    CatLib.Bar.faceIso (T).adjunction k (K) (Q) ≪≫
      MonadBar.complexCongr ((doubleModuleIso k H).symm.app (K))
        ((doubleModuleIso k H).symm.app (Q)) k

theorem double_unit (p : A) (x : k) :
    (X).ρ ((j₀) p) x = p.ofConv (Coopposite.of (1 : H)) * x :=
  (coadjoint_counit k H (K) p x).symm.trans (coadjoint_trivial k H p x)

theorem double_coregular (p : A) (g : D) :
    (X').ρ ((j₀) p) g = betaCoregular k H p g := double_f k H (Q) p g

/-- An intertwiner evaluated on the supplied list of functionals. -/
def value (n : ℕ) (g : P (L X) n ⟶ L X') (w : Fin n → A) : D :=
  g.hom.hom (w₀ X n w (1 : k))

theorem scaled_value (n : ℕ) (g : P (L X) n ⟶ L X') (w : Fin n → A) (x : k) :
    g.hom.hom (w₀ X n w x) = x • value k H n g w := by
  have hs (m : ℕ) (v : Fin m → A) : w₀ X m v x = x • w₀ X m v (1 : k) := by
    induction m with
    | zero => exact (mul_one x).symm
    | succ m ih =>
      exact (congrArg (prependDual k H (L X) m (v 0)) (ih (v ∘ Fin.succ))).trans
        (map_smul _ _ _)
  rw [hs, map_smul]
  rfl

end CatLib.DavydovYetter.Hopf
