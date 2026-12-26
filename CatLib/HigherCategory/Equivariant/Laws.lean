/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Pointwise laws of simplicial monoids, groups and their actions; freeness and contraction of
the universal space.
-/
public import CatLib.HigherCategory.Equivariant
public import CatLib.HigherCategory.HomotopyPullback.Laws
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
/-! # Lemmas on simplicial monoids acting on simplicial sets -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

section Monoid

variable (G : SSet.{u}) [MonObj G]

/-- Associativity of the product of simplices of a simplicial monoid. -/
theorem mulApp_assoc {n : SimplexCategoryᵒᵖ} (a b c : G.obj n) :
    mulApp G (mulApp G a b) c = mulApp G a (mulApp G b c) :=
  congrArg (fun f => f.app n ((a, b), c)) (MonObj.mul_assoc G)

/-- The unit simplex is a left unit for the product of simplices. -/
theorem oneApp_mulApp {n : SimplexCategoryᵒᵖ} (a : G.obj n) :
    mulApp G (oneApp G n) a = a :=
  congrArg (fun f => f.app n (PUnit.unit, a)) (MonObj.one_mul G)

/-- The unit simplex is a right unit for the product of simplices. -/
theorem mulApp_oneApp {n : SimplexCategoryᵒᵖ} (a : G.obj n) :
    mulApp G a (oneApp G n) = a :=
  congrArg (fun f => f.app n (a, PUnit.unit)) (MonObj.mul_one G)

/-- Simplicial operators preserve the unit simplices. -/
theorem map_oneApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    G.map θ (oneApp G n) = oneApp G m :=
  (congrArg (fun f => f PUnit.unit) ((MonObj.one (X := G)).naturality θ)).symm

variable (P : SSet.{u}) [ModObj G P]

/-- The unit simplex acts trivially. -/
theorem oneApp_smulApp {n : SimplexCategoryᵒᵖ} (p : P.obj n) :
    smulApp G P (oneApp G n) p = p :=
  congrArg (fun f => f.app n (PUnit.unit, p)) (ModObj.one_smul (M := G) P)

/-- A product of simplices acts as the composite of the two actions. -/
theorem mulApp_smulApp {n : SimplexCategoryᵒᵖ} (a b : G.obj n) (p : P.obj n) :
    smulApp G P (mulApp G a b) p = smulApp G P a (smulApp G P b p) :=
  congrArg (fun f => f.app n ((a, b), p)) (ModObj.mul_smul (M := G) P)

/-- Simplicial operators are compatible with the action. -/
theorem map_smulApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a : G.obj n) (p : P.obj n) :
    P.map θ (smulApp G P a p) = smulApp G P (G.map θ a) (P.map θ p) :=
  (congrArg (fun f => f (a, p)) ((ModObj.smul (M := G) (X := P)).naturality θ)).symm

end Monoid

section Group

variable (G : SSet.{u}) [GrpObj G]

/-- The inverse of a simplex of a simplicial group. -/
def invApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) : G.obj n :=
  (GrpObj.inv (X := G)).app n g

/-- The inverse simplex is a left inverse. -/
theorem invApp_mulApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) :
    mulApp G (invApp G g) g = oneApp G n :=
  congrArg (fun f => f.app n g) (GrpObj.left_inv G)

/-- The inverse simplex is a right inverse. -/
theorem mulApp_invApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) :
    mulApp G g (invApp G g) = oneApp G n :=
  congrArg (fun f => f.app n g) (GrpObj.right_inv G)

/-- Right cancellation in the simplices of a simplicial group. -/
theorem mulApp_right_cancel {n : SimplexCategoryᵒᵖ} {a b c : G.obj n}
    (h : mulApp G a c = mulApp G b c) : a = b := by
  have h' := congrArg (fun x => mulApp G x (invApp G c)) h
  simpa only [mulApp_assoc, mulApp_invApp, mulApp_oneApp] using h'

/-- Left cancellation in the simplices of a simplicial group. -/
theorem mulApp_left_cancel {n : SimplexCategoryᵒᵖ} {a b c : G.obj n}
    (h : mulApp G c a = mulApp G c b) : a = b := by
  have h' := congrArg (fun x => mulApp G (invApp G c) x) h
  simpa only [← mulApp_assoc, invApp_mulApp, oneApp_mulApp] using h'

/-- Simplicial operators preserve the inverses of simplices. -/
theorem map_invApp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (g : G.obj n) :
    G.map θ (invApp G g) = invApp G (G.map θ g) :=
  (congrArg (fun f => f g) ((GrpObj.inv (X := G)).naturality θ)).symm

/-- The inverse of the unit simplex is the unit simplex. -/
theorem invApp_oneApp (n : SimplexCategoryᵒᵖ) : invApp G (oneApp G n) = oneApp G n :=
  mulApp_left_cancel G ((mulApp_invApp G _).trans (mulApp_oneApp G _).symm)

/-- The inverse of a product of simplices is the product of the inverses in the other order. -/
theorem invApp_mulApp_rev {n : SimplexCategoryᵒᵖ} (a b : G.obj n) :
    invApp G (mulApp G a b) = mulApp G (invApp G b) (invApp G a) := by
  apply mulApp_left_cancel G (c := mulApp G a b)
  rw [mulApp_invApp, mulApp_assoc, ← mulApp_assoc G b, mulApp_invApp, oneApp_mulApp,
    mulApp_invApp]

end Group

section Maps

variable (G P Y : SSet.{u}) [MonObj G] [ModObj G P] [ModObj G Y]

theorem isModHom_iff_smulApp (f : P ⟶ Y) :
    IsModHom G f ↔ ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (p : P.obj c),
      f.app c (smulApp G P g p) = smulApp G Y g (f.app c p) := by
  constructor
  · intro h c g p
    exact congrArg (fun φ => φ.app c (g, p)) h.smul_hom
  · intro h
    refine ⟨?_⟩
    ext c x
    exact h c x.1 x.2

end Maps

section Forget

/-- A simplex of the internal hom is compatible with the simplicial operators. -/
theorem ihom_app_map {P Y : SSet.{u}} {n : SimplexCategoryᵒᵖ} (a : ((ihom P).obj Y).obj n)
    {c d : SimplexCategoryᵒᵖ} (b : n ⟶ c) (θ : c ⟶ d) (x : P.obj c) :
    a.app d (b ≫ θ) (P.map θ x) = Y.map θ (a.app c b x) :=
  congrArg (fun f => f x) (a.naturality θ b)

/-- The value of a simplex of the internal hom along a simplicial operator, on the image of a
simplex under that operator. -/
theorem ihom_app_map_id {P Y : SSet.{u}} {n : SimplexCategoryᵒᵖ} (a : ((ihom P).obj Y).obj n)
    {d : SimplexCategoryᵒᵖ} (θ : n ⟶ d) (x : P.obj n) :
    a.app d θ (P.map θ x) = Y.map θ (a.app n (𝟙 n) x) :=
  (congrArg (fun b => a.app d b (P.map θ x)) (Category.id_comp θ).symm).trans
    (ihom_app_map a (𝟙 n) θ x)

variable (G Y : SSet.{u}) [GrpObj G] [ModObj G Y]

end Forget

end HigherCat
