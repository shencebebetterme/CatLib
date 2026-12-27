/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:25:46 +08:00
-/
module

public import CatLib.Models.GradedVec.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Recognizing a decomposition into homogeneous lines

For graded spaces over any field, the dimensions of the fibres determine
the graded isomorphism class. The labels in a proposed direct sum need
not be distinct.
-/

@[expose] public section
noncomputable section

namespace CatLib.GradedVec

open CategoryTheory CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k I : Type u} [Field k]

/-- A chosen graded isomorphism from the identities `dim X i = dim Y i`. -/
def isoOfFiberFinrankEq (X Y : GradedVec k I)
    (dim : ∀ i : I, Module.finrank k (X.obj.obj ⟨i⟩) = Module.finrank k (Y.obj.obj ⟨i⟩)) :
    X ≅ Y :=
  ObjectProperty.isoMk _ (Discrete.natIso fun ⟨i⟩ =>
    (LinearEquiv.ofFinrankEq _ _ (dim i)).toModuleIso)

variable [DecidableEq I]

/-- The fibre of `line k a` in degree `i` has dimension `if a = i then 1 else 0`. -/
theorem line_finrank (k : Type u) [Field k] (a i : I) :
    Module.finrank k ((line k a).obj.obj ⟨i⟩) = if a = i then 1 else 0 := by
  classical
  change Module.finrank k (PLift (a = i) → k) = _
  rw [Module.finrank_pi]
  by_cases h : a = i <;> simp [h]

/-- A graded space with a single nonzero fibre of dimension `1` is a homogeneous line. -/
def isoLineOfFinrank (X : GradedVec k I) (a : I)
    (dim : ∀ i : I, Module.finrank k (X.obj.obj ⟨i⟩) = if a = i then 1 else 0) :
    X ≅ line k a :=
  isoOfFiberFinrankEq X _ fun i => (dim i).trans (line_finrank k a i).symm

/-- A family `f : J → I` of degrees specifies the summands of `X` if it
lists each degree exactly as many times as the dimension of its fibre. -/
def isoBiproductOfLines {J : Type*} [Fintype J] (X : GradedVec k I) (f : J → I)
    (dim : ∀ i : I, Module.finrank k (X.obj.obj ⟨i⟩) = ∑ j, if f j = i then 1 else 0) :
    X ≅ ⨁ fun j => line k (f j) := by
  let r := (Fintype.equivFin J).symm
  let L (j : Fin (Fintype.card J)) := line k (f (r j))
  refine Iso.trans (Y := ⨁ L) ?_ (biproduct.whiskerEquiv (f := L) (g := fun j => line k (f j)) r (fun _ => Iso.refl _))
  apply isoOfFiberFinrankEq
  intro i
  let e := (eval k i).mapBiproduct L ≪≫ ModuleCat.biproductIsoPi ((eval k i).obj ∘ L)
  refine (dim i).trans (Eq.trans ?_ e.toLinearEquiv.finrank_eq.symm)
  let (j : Fin (Fintype.card J)) : Module.Finite k (((eval k i).obj ∘ L) j) := (L j).property.2 i
  rw [Module.finrank_pi_fintype]
  rw [← r.sum_comp (fun j => if f j = i then (1 : ℕ) else 0)]
  exact Finset.sum_congr rfl fun j _ => (line_finrank k (f (r j)) i).symm

end CatLib.GradedVec
