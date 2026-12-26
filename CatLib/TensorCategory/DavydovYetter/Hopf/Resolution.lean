/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:25:46 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Induction
public import CatLib.TensorCategory.DavydovYetter.Hopf.Tail
public import CatLib.TensorCategory.DavydovYetter.Hopf.UniqueAction
public import CatLib.CategoryTheory.Homological.Bar.ModelTerm

/-! # The coadjoint bar resolution as a resolution by double modules

GHS (4.15)–(4.17). The differential starts at the coefficient, so it
uses the reversed signs compared with the internal Hochschild faces.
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
local notation "Ind" => inductionFunctor k H
local notation "G" => (V) ⋙ (Ind)
local notation "E" => centralModuleEquivalence k H
local notation "a" => inductionAdjunction k H
local notation "R" => CatLib.Bar.term (G)
variable (X : FiniteModuleRep k (reconstructed k H))

/-- The augmented resolution in actual D(H)-modules. -/
abbrev doubleResolution := CatLib.Bar.augmented (a).counit X

theorem double_resolves : (doubleResolution k H X).Resolves (V) :=
  CatLib.Bar.resolution (a) X

/-- The underlying H-module is the iterated coadjoint representation. -/
def resolutionIso (n : ℕ) : P (L X) n ≅ res (R n X) :=
  CatLib.Bar.modelTerm (T₀) (E) (a) X n

/-- In positive degrees restriction to the dual acts by multiplication
on the first factor. -/
theorem resolution_left (n : ℕ) (p q : A) (z : (P (L X) n).V) :
    (R (n+1) X).ρ ((j₀) p)
        ((resolutionIso k H X (n+1)).hom.hom.hom ((c) (P (L X) n) (q ⊗ₜ[k] z))) =
      (resolutionIso k H X (n+1)).hom.hom.hom
        ((c) (P (L X) n) ((p*q) ⊗ₜ[k] z)) := by
  let l := (CatLib.Bar.modelFree (T₀) (E) (a) X n).hom
  let v := (c) (P (L X) n) (q ⊗ₜ[k] z)
  refine (centralModule_apply k H (R (n+1) X) p (l.f.hom.hom v)).symm.trans ?_
  refine (module_comm k H l p v).symm.trans ?_
  exact congrArg l.f.hom.hom (coadjoint_mul k H (P (L X) n) p q z)

/-- Boundary in coadjoint coordinates. -/
theorem resolution_boundary (n : ℕ) :
    (resolutionIso k H X (n+1)).hom ≫ (V).map ((doubleResolution k H X).d n) =
      (-1 : ℤ)^n • (t X n ≫ (resolutionIso k H X n).hom) :=
  have : (E).functor.Additive := inferInstanceAs (E₀).Additive
  CatLib.Bar.modelTerm_d (T₀) (E) (a) X n

/-- Coordinates of decomposable tensors in the resolution. -/
def barWord (n : ℕ) (w : Fin n → A) (x : X.V) : (R n X).V :=
  (resolutionIso k H X n).hom.hom.hom (w₀ X n w x)

/-- GHS Corollary 4.6. The action on the final input has sign +,
and the first internal multiplication has sign `(-1)^n`. -/
theorem resolution_word (n : ℕ) (w : Fin (n+1) → A) (x : X.V) :
    ((doubleResolution k H X).d n).hom.hom (barWord k H X (n+1) w x) =
      barWord k H X n (w ∘ Fin.castSucc) (X.ρ ((j₀) (w (Fin.last n))) x) +
      ((-1 : ℤ)^n) • internalFaces (· * ·) n (fun v => barWord k H X n v x) w := by
  let f : (P (L X) n).V →ₗ[k] (R n X).V := (resolutionIso k H X n).hom.hom.hom
  have h := congrArg (fun g : P (L X) (n+1) ⟶ res (R n X) => g.hom.hom (w₀ X (n+1) w x))
    (resolution_boundary k H X n)
  refine h.trans ?_
  change ((-1 : ℤ)^n) • f ((t X n).hom.hom (w₀ X (n+1) w x)) = _
  rw [tail_word, smul_add, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    add_comm]
  rfl

end CatLib.DavydovYetter.Hopf
