/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:16:58 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Expansion
public import CatLib.TwoCategory.StateSum.TenJ.RankOne

/-! # The empty incidence array and the doubled 4-simplex

The empty array has partition function one. The double has five vertices,
ten edges, ten triangles, five tetrahedra and two oppositely oriented
4-simplices. Labelling it commutes with gluing. No topological
identification of this incidence array is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t

/-- Empty incidence array. -/
def empty : Geometry (E := Empty) (fun _ => Empty) Empty Empty where
  vertices := 0
  tetra := Empty.elim
  simplex := Empty.elim
  pos := Empty.elim
  incidence := Equiv.equivOfIsEmpty _ _
  matchesFace j := j.1.elim

namespace Double

/-- The edge numbers are the lexicographic order
`01 02 03 04 12 13 14 23 24 34`. Each triple gives the two short
edges and the long edge of the triangle in lexicographic order. -/
def sides : Fin 10 → Fin 10 × Fin 10 × Fin 10 :=
  ![(0,4,1), (0,5,2), (0,6,3), (1,7,2), (1,8,3),
    (2,9,3), (4,7,5), (4,8,6), (5,9,6), (7,9,8)]

/-- Triangles with a specified boundary. -/
abbrev triangle (a : Fin 10 × Fin 10 × Fin 10) := {i : Fin 10 // sides i = a}

/-- No missing or extraneous triangle labels. -/
def index : (Σ a, triangle a) ≃ Fin 10 := Equiv.sigmaFiberEquiv sides

/-- A single nondegenerate ordered 4-simplex. -/
def cell : Top triangle :=
  ⟨0,4,7,9,1,5,8,2,6,3,⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨4,rfl⟩,
    ⟨5,rfl⟩,⟨6,rfl⟩,⟨7,rfl⟩,⟨8,rfl⟩,⟨9,rfl⟩⟩

/-- Glue its two orientations along all five corresponding tetrahedra. -/
def complex : Geometry triangle Slot Bool := cell.double

end Double

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    [∀ X Y : B, Abelian (X ⟶ Y)]

/-- Labelling and doubling commute, including the entire gluing bijection. -/
theorem Top.double_network {E : Type*} {T : E × E × E → Type*} (s : Top T)
    (x : E → Edge B) (f : Extension G x T) :
    s.double.network G x f = (s.label G (fun e => (x e).obj)
      (fun a j => (f a j).rep)).double := by
  have eq : ∀ (M N : Network G Slot Bool), M.tetra = N.tetra →
      M.simplex = N.simplex → M.pos = N.pos → M.incidence = N.incidence → M = N := by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ rfl rfl rfl rfl
    rfl
  refine eq _ _ ?_ ?_ ?_ ?_
  · funext i
    cases i <;> rfl
  · rfl
  · rfl
  · rfl

variable (k : Type t) [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X Y : B, Linear k (X ⟶ Y)] [FinitePresemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (h : TensorLinear k G)

omit [CharZero k] in
theorem Network.amplitude_of_empty (N : Network G Empty Empty) :
    N.amplitude S h = 1 := by
  rw [Network.amplitude, Network.frontValue_eq_sum _ _ _ _
    (κ := fun _ => Unit) (fun i => i.elim)]
  simp

/-- The empty contraction and both empty products of local weights are one. -/
theorem partition_empty : empty.partition k S h = 1 := by
  rw [Geometry.partition_factor]
  simp [empty, triangleFactor, Network.amplitude_of_empty]

/-- The normalized double as a sum of actual pairs of 10j symbols
contracted on their matching faces. -/
theorem Double.partition_eq :
    letI := colorFintype k G triangle
    complex.partition k S h = ∑ c : Coloring G triangle,
      complex.weight k S h c.1 c.2 *
      (cell.label G (fun e => (c.1 e).obj) (fun a j => (c.2 a j).rep)).double.amplitude S h := by
  let := colorFintype k G triangle
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Geometry.term, complex, Top.double_network]

end CatLib.TwoCategory.StateSum.TenJ
