/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:10:41 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Front
public import CatLib.TwoCategory.StateSum.TenJ.TransportNetwork
public import CatLib.TwoCategory.StateSum.TenJ.TransportLift

/-! # Independence of the triangle representatives

Douglas–Reutter, Lemma 4.1.4. Edge objects stay fixed, and we use
one choice of invertible 2-cell for each triangle across its occurrences.
No compatibility with the tensor interchanger is required as input.
The last result specializes the contraction to the front surface trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

namespace Simplex.Change
variable {s : Simplex G} (d : Change s) [LocallyLinear k B] (h : TensorLinear k G)

/-- The 10j symbol of either sign intertwines the five face changes
induced by the ten triangle isomorphisms. -/
theorem form_invariance (T : CyclicTrace k (s.input ⟶ s.e04) k)
    (o : Bool) (x : ∀ i, (s.face o i).space) :
    d.target.form h T o (fun i => d.send k o i (x i)) = s.form h T o x :=
  d.form h T d.lift o x

end Simplex.Change

namespace Network.Change
variable {ι σ : Type*} {N : Network G ι σ} (d : Change N) [Fintype σ]
    (h : TensorLinear k G)

section
variable [LocallyLinear k B] (T : ∀ X Y : B, CyclicTrace k (X ⟶ Y) k)

/-- Equality before summing over tetrahedral spaces, on decomposable
vectors of the global state space. -/
theorem action_invariance
    (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg) :
    (∏ u, (d.target.simplex u).form h (T _ _) (d.target.pos u)
      (d.target.deliver (k := k) (fun i => (d.tetra i).pos k (x i))
        (fun i => (d.tetra i).neg k (y i)) u)) =
    ∏ u, (N.simplex u).form h (T _ _) (N.pos u) (N.deliver (k := k) x y u) :=
  d.action h T (fun u => (d.simplex u).lift) x y

variable (k) in
/-- The tensor product of all positive and negative tetrahedral transports. -/
def boundary : N.domain k ≃ₗ[k] d.target.domain k :=
  TensorProduct.congr (PiTensorProduct.congr fun i => (d.tetra i).pos k)
    (PiTensorProduct.congr fun i => (d.tetra i).neg k)

/-- The full global linear action commutes with change of representatives,
including non-decomposable boundary vectors. -/
theorem action_comp_boundary :
    (d.target.action h T).comp (d.boundary k).toLinearMap = N.action h T := by
  apply TensorProduct.ext'
  intro x y
  induction x using PiTensorProduct.induction_on with
  | add _ _ a b => rw [TensorProduct.add_tmul, map_add, map_add, a, b]
  | smul_tprod r x =>
    rw [← TensorProduct.smul_tmul', map_smul, map_smul]
    apply congrArg (r • ·)
    induction y using PiTensorProduct.induction_on with
    | add _ _ a b => rw [TensorProduct.tmul_add, map_add, map_add, a, b]
    | smul_tprod s y =>
      rw [TensorProduct.tmul_smul, map_smul, map_smul]
      apply congrArg (s • ·)
      rw [LinearMap.comp_apply,LinearEquiv.coe_coe,boundary,TensorProduct.congr_tmul,
        PiTensorProduct.congr_tprod,PiTensorProduct.congr_tprod,
        d.target.action_apply,N.action_apply]
      exact d.action_invariance h T x y

variable [Fintype ι] [∀ i, FiniteDimensional k (N.tetra i).Pos]
    [∀ i, (N.pairing T i).IsPerfPair] [∀ i, FiniteDimensional k (d.target.tetra i).Pos]
    [∀ i, (d.target.pairing T i).IsPerfPair]

/-- The canonical contraction is independent of triangle representatives. -/
theorem invariance : d.target.value h T = N.value h T :=
  d.value h T (fun u => (d.simplex u).lift)

end

variable [Fintype ι] [IsAlgClosed k] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]

/-- In particular, the contraction from the front trace of an actual
planar structure needs no additional assumptions on tetrahedral spaces. -/
theorem frontValue (P : Planar B) (D : ∀ X, Σ Y, G.DualPair X Y) :
    d.target.frontValue P h D = N.frontValue P h D := by
  let (i : ι) := (N.tetra i).finite k
  let (i : ι) := (d.target.tetra i).finite k
  exact d.invariance h (surface P h D)

end Network.Change
end CatLib.TwoCategory.StateSum.TenJ
