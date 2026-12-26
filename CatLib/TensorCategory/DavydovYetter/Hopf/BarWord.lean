/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:54:46 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularDouble
public import CatLib.TensorCategory.DavydovYetter.Hopf.Resolution
public import CatLib.CategoryTheory.Homological.Bar.ModelUnit

/-! # The inner and outer recursions on coadjoint bar words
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
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
local notation "T" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "V" => FiniteModuleRep.restrict k (ofAlgebra k H)
local notation "j" => ofReverse k H
local notation "T₀" => HopfDouble.Relative.monad (T)
local notation "res" => CategoryTheory.Functor.obj (V)
local notation "E₀" => centralModuleFunctor k H
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear
local notation "P" => MonadBar.term (T₀)
local notation "L" => fun X => Monad.Algebra.A (CategoryTheory.Functor.obj (E₀) X)
local notation "Ind" => inductionFunctor k H
local notation "G" => (V) ⋙ (Ind)
local notation "E" => centralModuleEquivalence k H
local notation "a" => inductionAdjunction k H
local notation "R" => CatLib.Bar.term (G)

variable (X : FiniteModuleRep k (reconstructed k H))

/-- The vector produced by inserting the dual unit. -/
theorem resolution_unit (n : ℕ) (z : (P (L X) n).V) :
    (resolutionIso k H X (n+1)).hom.hom.hom (((T).unit (P (L X) n)).hom.hom z) =
      (CatLib.Bar.outer (G) n X).hom.hom.hom
        ((((a).unit.app (res (R n X))).hom.hom) ((resolutionIso k H X n).hom.hom.hom z)) :=
  congrArg (fun g : P (L X) n ⟶ res (R (n+1) X) => g.hom.hom z)
    (CatLib.Bar.modelTerm_unit (T₀) (E) (a) X n)

/-- Add a functional at the outside of the resolution. -/
def insertDual (p : A) (x : X.V) : ((G).obj X).V :=
  ((G).obj X).ρ ((j) p) (((a).unit.app (res X)).hom.hom x)

theorem insertDual_one (x : X.V) :
    insertDual k H X 1 x = ((a).unit.app (res X)).hom.hom x := by
  rw [insertDual, map_one, map_one, Module.End.one_apply]

theorem barWord_cons (n : ℕ) (p : A) (w : Fin n → A) (x : X.V) :
    barWord k H X (n+1) (Fin.cons p w) x =
      (CatLib.Bar.outer (G) n X).hom.hom.hom
        (insertDual k H (R n X) p (barWord k H X n w x)) := by
  let z := word k H (L X) n w x
  have e := resolution_left k H X n p 1 z
  rw [mul_one, coadjoint_unit, resolution_unit] at e
  refine (congrArg (resolutionIso k H X (n+1)).hom.hom.hom
    (word_cons k H (L X) n p w x)).trans ?_
  exact e.symm.trans ((CatLib.Bar.outer (G) n X).hom.comm ((j) p) _).symm

theorem barWord_empty (w : Fin 0 → A) (x : X.V) : barWord k H X 0 w x = x := by
  change (resolutionIso k H X 0).hom.hom.hom x = x
  have e : (resolutionIso k H X 0).hom = 𝟙 (res X) := by
    change 𝟙 _ ≫ (T₀).forget.map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id, id_comp]
    rfl
  rw [e]
  rfl

/-- Adding a functional next to the original coefficient is equivalent to
starting with the induced object and one fewer free factor. -/
theorem barWord_snoc (n : ℕ) (w : Fin n → A) (p : A) (x : X.V) :
    barWord k H X (n+1) (Fin.snoc w p) x =
      barWord k H ((G).obj X) n w (insertDual k H X p x) := by
  induction n with
  | zero =>
    have h : (Fin.snoc w p : Fin 1 → A) = Fin.cons p w := by
      funext i
      have : i = Fin.last 0 := Fin.eq_zero i
      rw [this, Fin.snoc_last]
      rfl
    rw [h, barWord_cons, barWord_empty, barWord_empty]
    rfl
  | succ n ih =>
    obtain ⟨q, u, rfl⟩ := Fin.exists_cons w
    rw [← Fin.cons_snoc_eq_snoc_cons, barWord_cons, ih, barWord_cons]
    rfl

end CatLib.DavydovYetter.Hopf
