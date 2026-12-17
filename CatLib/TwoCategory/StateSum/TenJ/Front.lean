/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:08:43 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Global
public import CatLib.TwoCategory.StateSum.Pivotal.Front

/-! # The categorical 10j action with front closure

Use the surface trace obtained by bending into the simple tensor unit
and applying the planar trace. Its nondegeneracy constructs the entire
canonical associated state without a separate perfect pairing hypothesis.
In a spherical theory the two closures agree. Only front closure is
needed for these formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}

/-- Choose right duality data from the duality property of a Gray monoid. -/
def chosen (d : G.HasDuals) (X : B) : Σ Y, G.DualPair X Y :=
  ⟨(d.right X).choose, (d.right X).choose_spec.some⟩

variable {k : Type t} [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
    (P : Planar B) (h : TensorLinear k G) (D : ∀ X, Σ Y, G.DualPair X Y)

/-- Close first around the object, then take the scalar planar trace. -/
def surface (X Y : B) : CyclicTrace k (X ⟶ Y) k := P.front k h (D X).2 Y

namespace Tetra
variable (q : Tetra G)

omit [SimpleObject G.unit] in
/-- Finite dimensionality of the positive associator space. -/
theorem finite (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] : FiniteDimensional k q.Pos := by
  let := LocallyFiniteSemisimple.finite (k := k) q.input q.e03
  exact inferInstanceAs (FiniteDimensional k (q.left ⟶ q.right))

/-- The two associator spaces are dual under front closure. -/
theorem perfect :
    ((surface P h D q.input q.e03).contraction q.left q.right).IsPerfPair := by
  let := q.finite k
  exact CyclicTrace.perfect _ _ _ (P.radical_front k h (D q.input).2 q.left q.right)
    (P.radical_front k h (D q.input).2 q.right q.left)

/-- Local canonical state as a map from the ground field. -/
def copairing : k →ₗ[k] q.Pos ⊗[k] q.Neg := by
  let := q.finite k
  let := q.perfect P h D
  exact LinearMap.toSpanSingleton k _ (cup ((surface P h D q.input q.e03).contraction
    q.left q.right))

end Tetra

namespace Network
variable {ι σ : Type*} (N : Network G ι σ)

local instance finite (i : ι) : FiniteDimensional k (N.tetra i).Pos :=
  (N.tetra i).finite k

instance frontPerfect (i : ι) : (N.pairing (surface P h D) i).IsPerfPair :=
  (N.tetra i).perfect P h D

variable [Fintype ι]

/-- The full canonical associated state from actual planar adjunctions and
object cups, with no rank or nondegeneracy assumptions on the face spaces. -/
def frontState : N.domain k := N.state (surface P h D)

variable [Fintype σ]

/-- Evaluation of the closed labelled diagram using front traces. -/
def frontValue : k := N.action h (surface P h D) (N.frontState P h D)

/-- Contraction in arbitrary local bases. Changing any of the bases keeps
the same left-hand side. -/
theorem frontValue_eq_sum [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos) :
    N.frontValue P h D = ∑ a : ∀ i, κ i, ∏ u,
      (N.simplex u).form h (surface P h D _ _) (N.pos u) (N.deliver (k := k)
        (fun i => b i (a i)) (fun i => (N.pairing (surface P h D) i).toPerfPair.symm
          ((b i).coord (a i))) u) :=
  N.value_eq_sum h (surface P h D) b

end Network
end CatLib.TwoCategory.StateSum.TenJ
