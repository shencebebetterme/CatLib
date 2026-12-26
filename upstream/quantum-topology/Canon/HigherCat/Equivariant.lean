/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simplicial sets with an action of a simplicial monoid: equivariant mapping spaces,
the universal space and homotopy fixed points.
-/
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Mod

@[expose] public section
/-! # Equivariant mapping spaces and homotopy fixed points of simplicial sets -/

open CategoryTheory MonoidalCategory Simplicial

universe u

namespace HigherCat

section Pointwise

variable (G : SSet.{u}) [MonObj G]

/-- The product of two simplices of the same dimension of a monoid object of simplicial sets. -/
def mulApp {n : SimplexCategoryᵒᵖ} (a b : G.obj n) : G.obj n :=
  (MonObj.mul (X := G)).app n (a, b)

/-- The unit simplex in a given dimension of a monoid object of simplicial sets. -/
def oneApp (n : SimplexCategoryᵒᵖ) : G.obj n :=
  (MonObj.one (X := G)).app n PUnit.unit

variable (P : SSet.{u}) [ModObj G P]

/-- The action of a simplex of a monoid object on a simplex of the same dimension of a
simplicial set on which it acts. -/
def smulApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) (p : P.obj n) : P.obj n :=
  (ModObj.smul (M := G) (X := P)).app n (g, p)

end Pointwise

/-- The simplicial set `map(P, Y)^G` of equivariant maps between two simplicial sets `P` and `Y`
with an action of a simplicial monoid `G`, as a subcomplex of the internal hom from `P` to `Y`.
An `n`-simplex of the internal hom is a family of maps `P.obj c ⟶ Y.obj c` indexed by the
simplicial operators `b : n ⟶ c` (equivalently a map from the product of `P` with the standard
`n`-simplex to `Y`, the monoid acting trivially on the simplex); it belongs to the subcomplex
when each of these maps commutes with the action of the simplices of `G` of that dimension.
The vertices are the equivariant maps from `P` to `Y`, the edges the equivariant homotopies.

With `P` the universal space of a simplicial group this is the simplicial set of homotopy fixed
points, `HigherCat.homotopyFixedPoints`. No base points are given. A base point fixed by a group
is an action of the group with a zero adjoined, the zero sending every simplex to the base
point, and the maps equivariant for this monoid are the equivariant maps that preserve the base
point: this is why the acting object is a monoid.

See more: standard textbooks
Convention: formed for every simplicial monoid acting on two simplicial sets, with no base points, as `map(EG, X)^G` is for a `G`-simplicial set `X`; the pointed equivariant maps of pointed simplicial sets are the case of a group with a zero adjoined that sends everything to the base point. -/
def equivariantHom (G P Y : SSet.{u}) [MonObj G] [ModObj G P] [ModObj G Y] :
    ((ihom P).obj Y).Subcomplex where
  obj n := {a | ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c) (g : G.obj c) (p : P.obj c),
    a.app c b (smulApp G P g p) = smulApp G Y g (a.app c b p)}
  map θ _ ha c b g p := ha c (θ ≫ b) g p

/-- The universal space of a simplicial set `G`: its `q`-simplices are the families of `q + 1`
simplices of `G` of dimension `q`, indexed by the vertices of the `q`-simplex, and a simplicial
operator acts on the entries and reindexes the family. This is the diagonal of the two-sided bar
construction `B(G, G, ∗)` formed in every simplicial degree of `G`, in its homogeneous form. For
a simplicial group it is weakly contractible, and the group acts freely on it by left
multiplication on every entry. -/
def homotopyFixedPoints.universalSpace (G : SSet.{u}) : SSet.{u} where
  obj n := Fin n.unop.len.succ → G.obj n
  map θ := ↾fun g i => G.map θ (g (θ.unop.toOrderHom i))
  map_id n := by
    ext g i
    simp
  map_comp θ τ := by
    ext g i
    simp

/-- A simplicial monoid acts on its universal space by left multiplication on every entry. -/
instance homotopyFixedPoints.universalSpace.instModObj (G : SSet.{u}) [MonObj G] :
    ModObj G (homotopyFixedPoints.universalSpace G) where
  smul :=
    { app := fun n => ↾fun x i => mulApp G x.1 (x.2 i)
      naturality := fun n m θ => by
        ext x
        funext i
        exact (congrArg (fun f => f (x.1, x.2 (θ.unop.toOrderHom i)))
          ((MonObj.mul (X := G)).naturality θ)) }
  one_smul := by
    ext n x
    funext i
    exact congrArg (fun f => f.app n (PUnit.unit, x.2 i)) (MonObj.one_mul G)
  mul_smul := by
    ext n x
    funext i
    exact congrArg (fun f => f.app n ((x.1.1, x.1.2), x.2 i)) (MonObj.mul_assoc G)

end HigherCat
