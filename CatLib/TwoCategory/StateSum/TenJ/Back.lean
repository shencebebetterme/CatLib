/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:13:20 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Spherical
public import CatLib.TwoCategory.StateSum.Pivotal.BackRadical

/-! # Closure independence of the canonical state and the 10j action

Douglas–Reutter, §§2.3 and 3.3. Each tetrahedron has a perfect pairing
using back closure even before imposing sphericality. One can choose
closures independently at each tetrahedron and each 4-simplex.
Sphericality makes both the canonical tensor and the linear functional
independent of every choice, hence also their contraction.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray PiTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

namespace Network
variable {ι σ : Type*} (N : Network G ι σ)

section
variable [Fintype ι] [∀ i, FiniteDimensional k (N.tetra i).Pos]

/-- Canonical tensor with a separate trace at each tetrahedron. -/
def stateFor (T : ι → ∀ X Y : B, CyclicTrace k (X ⟶ Y) k)
    [∀ i, (N.pairing (T i) i).IsPerfPair] : N.domain k :=
  productCup (fun i => N.pairing (T i) i)

theorem stateFor_congr (T U : ι → ∀ X Y : B, CyclicTrace k (X ⟶ Y) k)
    [∀ i, (N.pairing (T i) i).IsPerfPair] [∀ i, (N.pairing (U i) i).IsPerfPair]
    (e : T = U) : N.stateFor T = N.stateFor U := by
  subst U
  rfl

end

variable [LocallyLinear k B] [Fintype σ] (h : TensorLinear k G)
    (T : σ → ∀ X Y : B, CyclicTrace k (X ⟶ Y) k)

/-- Global 10j action with a separate trace at each signed simplex. -/
def actionFor : N.domain k →ₗ[k] k :=
  (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k σ k).compMultilinearMap
    (N := fun u i => ((N.simplex u).face (N.pos u) i).space)
    (fun u => (N.simplex u).form h (T u _ _) (N.pos u)))).comp (N.reorder k).toLinearMap

theorem actionFor_apply (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg) :
    N.actionFor h T (tprod k x ⊗ₜ[k] tprod k y) =
      ∏ u, (N.simplex u).form h (T u _ _) (N.pos u) (N.deliver (k := k) x y u) := by
  rw [actionFor, LinearMap.comp_apply, LinearEquiv.coe_coe, reorder_apply,
    PiTensorProduct.lift.tprod]
  rfl

end Network

private theorem eq_of_tr_eq {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {a b : CyclicTrace k C k} (e : ∀ f u, a.tr f u = b.tr f u) : a = b := by
  cases a
  cases b
  congr 1
  exact funext fun f => LinearMap.ext (e f)

variable [IsAlgClosed k] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (h : TensorLinear k G)

/-- Sphericality identifies the entire trace family used in the tensor construction. -/
theorem backTrace_eq_front (hs : S.Spherical) :
    S.backTrace k h = surface S.planar h (bends S) := by
  funext X Y
  exact eq_of_tr_eq fun _ u => (S.trace_back k h hs u).symm

/-- A true flag closes a coupon on the back, a false flag on the front. -/
def selectTrace (back : Bool) : ∀ X Y : B, CyclicTrace k (X ⟶ Y) k :=
  if back then S.backTrace k h else surface S.planar h (bends S)

theorem selectTrace_eq (hs : S.Spherical) (back : Bool) :
    selectTrace S h back = surface S.planar h (bends S) := by
  simp only [selectTrace, backTrace_eq_front S h hs, ite_self]

omit [IsAlgClosed k] in
private theorem cup_of_eq {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] [FiniteDimensional k U]
    {p q : V →ₗ[k] U →ₗ[k] k} [p.IsPerfPair] [q.IsPerfPair] (e : p = q) :
    cup p = cup q := by
  subst q
  rfl

namespace Tetra
variable (q : Tetra G)

/-- Back closure pairs the two oriented face spaces perfectly, without sphericality. -/
theorem backPerfect :
    ((S.backTrace k h q.input q.e03).contraction q.left q.right).IsPerfPair := by
  let := q.finite k
  exact CyclicTrace.perfect _ _ _ (S.back_radical k h q.left q.right)
    (S.back_radical k h q.right q.left)

/-- The canonical tensor for one tetrahedron, using the back pairing. -/
def backCopairing : k →ₗ[k] q.Pos ⊗[k] q.Neg := by
  let := q.finite k
  let := q.backPerfect S h
  exact LinearMap.toSpanSingleton k _ (cup ((S.backTrace k h q.input q.e03).contraction
    q.left q.right))

theorem backCopairing_eq_copairing (hs : S.Spherical) :
    q.backCopairing S h = q.copairing S.planar h (bends S) := by
  let := q.finite k
  let := q.backPerfect S h
  let := q.perfect S.planar h (bends S)
  exact congrArg (LinearMap.toSpanSingleton k _) (cup_of_eq (congrArg
    (fun T : ∀ X Y : B, CyclicTrace k (X ⟶ Y) k => (T q.input q.e03).contraction
      q.left q.right) (backTrace_eq_front S h hs)))

end Tetra

namespace Network
variable {ι σ : Type*} (N : Network G ι σ)

local instance finiteBack (i : ι) : FiniteDimensional k (N.tetra i).Pos :=
  (N.tetra i).finite k

instance backPerfect (i : ι) : (N.pairing (S.backTrace k h) i).IsPerfPair :=
  (N.tetra i).backPerfect S h

instance selectPerfect (back : Bool) (i : ι) :
    (N.pairing (selectTrace S h back) i).IsPerfPair := by
  cases back
  · exact (N.tetra i).perfect S.planar h (bends S)
  · exact (N.tetra i).backPerfect S h

section
variable [Fintype ι]

/-- The canonical associated state constructed entirely with back pairings. -/
def backState : N.domain k := N.state (S.backTrace k h)

/-- Choose the closure at each tetrahedron independently. -/
def mixedState (face : ι → Bool) : N.domain k :=
  N.stateFor (fun i => selectTrace S h (face i))

theorem mixedState_eq_frontState (hs : S.Spherical) (face : ι → Bool) :
    N.mixedState S h face = N.frontState S.planar h (bends S) :=
  N.stateFor_congr (fun i => selectTrace S h (face i)) (fun _ => surface S.planar h (bends S))
    (funext fun i => selectTrace_eq S h hs (face i))

theorem backState_eq_frontState (hs : S.Spherical) :
    N.backState S h = N.frontState S.planar h (bends S) :=
  N.mixedState_eq_frontState S h hs (fun _ => true)

end

variable [Fintype σ]

/-- Choose the closure at each signed 4-simplex independently. -/
def mixedAction (cell : σ → Bool) : N.domain k →ₗ[k] k :=
  N.actionFor h (fun u => selectTrace S h (cell u))

theorem mixedAction_eq_action (hs : S.Spherical) (cell : σ → Bool) :
    N.mixedAction S h cell = N.action h (surface S.planar h (bends S)) := by
  simp only [mixedAction, selectTrace_eq S h hs]
  rfl

variable [Fintype ι]

/-- Evaluate the back action on the back canonical state. -/
def backValue : k := N.action h (S.backTrace k h) (N.backState S h)

/-- The two sets of choices need not agree along incidences. -/
def mixedValue (face : ι → Bool) (cell : σ → Bool) : k :=
  N.mixedAction S h cell (N.mixedState S h face)

/-- Complete-state expansion using each tetrahedron's chosen pairing
to form its own dual basis. This calculation does not require sphericality. -/
theorem mixedValue_eq_sum (face : ι → Bool) (cell : σ → Bool) [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos) :
    N.mixedValue S h face cell = ∑ a : ∀ i, κ i, ∏ u,
      (N.simplex u).form h (selectTrace S h (cell u) _ _) (N.pos u)
        (N.deliver (k := k) (fun i => b i (a i))
          (fun i => (N.pairing (selectTrace S h (face i)) i).toPerfPair.symm
            ((b i).coord (a i))) u) := by
  rw [mixedValue, mixedState, stateFor, productCup_eq_sum _ b, map_sum]
  exact Finset.sum_congr rfl fun a _ => N.actionFor_apply h (fun u => selectTrace S h (cell u)) _ _

theorem mixedValue_eq_amplitude (hs : S.Spherical) (face : ι → Bool) (cell : σ → Bool) :
    N.mixedValue S h face cell = N.amplitude S h := by
  rw [mixedValue, mixedAction_eq_action S h N hs, mixedState_eq_frontState S h N hs]
  rfl

theorem backValue_eq_frontValue (hs : S.Spherical) :
    N.backValue S h = N.frontValue S.planar h (bends S) :=
  N.mixedValue_eq_amplitude S h hs (fun _ => true) (fun _ => true)

end Network
end CatLib.TwoCategory.StateSum.TenJ
