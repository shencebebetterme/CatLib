/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:28:07 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.TransportInvariance
public import CatLib.TwoCategory.StateSum.TenJ.Partition
public import CatLib.TwoCategory.StateSum.Pivotal.DimensionPairing

/-! # Changing triangle representatives in the normalized sum

Douglas–Reutter, §4.1.1. Assigning one isomorphism to each triangle
automatically gives compatible changes at all incident tetrahedra,
even if the array has repeated boundary faces.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {E : Type*} {T : E × E × E → Type*} {ι σ : Type*}

section
variable {x : E → B}
    {f : ∀ a, T a → (G.obj (x a.1) (x a.2.1) ⟶ x a.2.2)}
    (d : ∀ a j, Replacement (f a j))

/-- Use the four assigned replacements of a wall's triangles. -/
def Wall.change (q : Wall T) : (q.label G x f).Change :=
  ⟨d _ q.t012, d _ q.t013, d _ q.t023, d _ q.t123⟩

/-- Use the ten assigned replacements of a simplex's triangles. -/
def Top.change (s : Top T) : (s.label G x f).Change :=
  ⟨d _ s.t012, d _ s.t013, d _ s.t014, d _ s.t023, d _ s.t024, d _ s.t034,
    d _ s.t123, d _ s.t124, d _ s.t134, d _ s.t234⟩

private theorem Top.change_slot (s : Top T) (o : Bool) (i : Slot) :
    HEq ((s.face o i).1.change d) ((s.change d).slot o i) := by
  cases o <;> cases i <;> rfl

variable (K : Geometry T ι σ)

private theorem Geometry.change_copies (i : ι ⊕ ι) :
    HEq ((K.label G x f).changeCopies (fun j => (K.tetra j).change d) i)
      ((Sum.elim (fun j => (K.tetra j,true)) (fun j => (K.tetra j,false)) i).1.change d) := by
  cases i <;> rfl

/-- The incidence equality implies compatibility of both signed copies. -/
def Geometry.change : (K.label G x f).Change where
  tetra i := (K.tetra i).change d
  simplex u := (K.simplex u).change d
  compatible j := by
    refine (K.change_copies d (K.incidence j)).trans ?_
    rw [K.matchesFace j]
    exact (K.simplex j.1).change_slot d _ _

variable {k : Type*} [Field k] [IsAlgClosed k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [SimpleObject G.unit] [Fintype ι] [Fintype σ]

/-- The contraction for an arbitrary labelling is invariant under
a triangle-wise choice of isomorphic 1-morphisms. -/
theorem Geometry.amplitude_change (S : Surface G) (lin : TensorLinear k G) :
    (K.label G x (fun a j => (d a j).target)).amplitude S lin =
      (K.label G x f).amplitude S lin :=
  (K.change d).frontValue lin S.planar (bends S)

end

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B] [SimpleObject G.unit] (S : Surface G) (lin : TensorLinear k G)
    [Fintype E] [∀ a, Fintype (T a)] [Fintype ι] [Fintype σ] (K : Geometry T ι σ)

/-- Even the chosen representatives may depend on the entire colouring.
Evaluate both the triangle dimensions and the contraction on those
representatives. The result is the normalized partition function. -/
theorem Geometry.partition_change
    (d : ∀ c : Coloring G T, ∀ a j, Replacement (c.2 a j).rep) :
    letI := colorFintype k G T
    ∑ c : Coloring G T, (dimension k B)⁻¹ ^ K.vertices *
      (∏ e, (c.1 e).weight k S lin) * (∏ a, ∏ j : T a, S.dim k lin (d c a j).target) *
      (K.label G (fun e => (c.1 e).obj) (fun a j => (d c a j).target)).amplitude S lin =
        K.partition k S lin := by
  let := colorFintype k G T
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [K.amplitude_change (x := fun e => (c.1 e).obj) (f := fun a j => (c.2 a j).rep) (d c) S lin]
  simp_rw [← S.dim_iso k lin (d c _ _).iso]
  rfl

end CatLib.TwoCategory.StateSum.TenJ
