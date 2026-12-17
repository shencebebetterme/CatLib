/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:03:31 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Face
public import CatLib.TwoCategory.StateSum.TenJ.Product

/-! # Contracting a closed network of 10j symbols

Douglas–Reutter, Definitions 3.3.7–10. The incidence data we need
from a closed labelled triangulation are the signed simplices,
the tetrahedra and a bijection from the boundary occurrences to
the two signed copies of each tetrahedron. The canonical state,
the global action and the scalar obtained by contraction are all
defined on genuine tensor products.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped TensorProduct
open PiTensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    {ι σ : Type*}

/-- One positive and one negative occurrence of every tetrahedron. -/
def copies (q : ι → Tetra G) : ι ⊕ ι → Face G
  | .inl i => ⟨q i, true⟩
  | .inr i => ⟨q i, false⟩

/-- A closed labelled incidence diagram. The equation `matchesFace`
checks all four triangle labels, all six edge labels and the sign. -/
structure Network (G : MonoidStructure B) (ι σ : Type*) where
  tetra : ι → Tetra G
  simplex : σ → Simplex G
  pos : σ → Bool
  incidence : (Σ _ : σ, Slot) ≃ ι ⊕ ι
  matchesFace (j : Σ _ : σ, Slot) :
    copies tetra (incidence j) = (simplex j.1).face (pos j.1) j.2

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

/-- Transport a face vector along an identification of labelled, signed faces. -/
def Face.transport (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    {f g : Face G} (e : f = g) : f.space ≃ₗ[k] g.space := by
  subst g
  exact LinearEquiv.refl _ _

namespace Network
variable (N : Network G ι σ)

/-- The two tensor factors hold all positive and all negative occurrences. -/
abbrev domain (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] :=
  (⨂[k] i, (N.tetra i).Pos) ⊗[k] (⨂[k] i, (N.tetra i).Neg)

/-- Reorder the two copies into the five local slots for each simplex. -/
def reorder (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)] :
    N.domain k ≃ₗ[k] ⨂[k] j : Σ _ : σ, Slot, ((N.simplex j.1).face (N.pos j.1) j.2).space :=
  (tmulEquivDep k (fun i => (copies N.tetra i).space)).trans
    ((reindex k (fun i => (copies N.tetra i).space) N.incidence.symm).trans
      (PiTensorProduct.congr fun j => Face.transport k (N.matchesFace j)))

private theorem route {K : Type*} [Field K] {I J : Type*}
    (U : I ⊕ I → Type*) (V : J → Type*) [∀ i, AddCommGroup (U i)]
    [∀ j, AddCommGroup (V j)] [∀ i, Module K (U i)] [∀ j, Module K (V j)]
    (e : J ≃ I ⊕ I) (f : ∀ j, U (e j) ≃ₗ[K] V j)
    (x : ∀ i, U (.inl i)) (y : ∀ i, U (.inr i)) :
    PiTensorProduct.congr f (reindex K U e.symm
      (tmulEquivDep K U (tprod K x ⊗ₜ[K] tprod K y))) =
      tprod K (fun j => f j (Sum.rec (motive := U) x y (e j))) := by
  rw [tmulEquivDep_apply, reindex_tprod]
  exact congr_tprod f (fun j => Sum.rec (motive := U) x y (e j))

variable [LocallyLinear k B] (h : TensorLinear k G)
    (T : ∀ X Y : B, CyclicTrace k (X ⟶ Y) k) [Fintype σ]

/-- Multiply the individual 10j symbols, in local face order. -/
def factors : MultilinearMap k
    (fun j : Σ _ : σ, Slot => ((N.simplex j.1).face (N.pos j.1) j.2).space) k :=
  (MultilinearMap.mkPiAlgebra k σ k).compMultilinearMap
    (N := fun u i => ((N.simplex u).face (N.pos u) i).space)
    (fun u => (N.simplex u).form h (T _ _) (N.pos u))

/-- The global 10j action on positive and negative associator vectors. -/
def action : N.domain k →ₗ[k] k := (PiTensorProduct.lift (N.factors h T)).comp
  (N.reorder k).toLinearMap

/-- The vector delivered to each simplex by a pure boundary state. -/
def deliver (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg)
    (u : σ) (i : Slot) : ((N.simplex u).face (N.pos u) i).space :=
  Face.transport k (N.matchesFace ⟨u,i⟩)
    (Sum.rec (motive := fun i => (copies N.tetra i).space) x y (N.incidence ⟨u,i⟩))

omit [LocallyLinear k B] [Fintype σ] in
theorem reorder_apply (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg) :
    N.reorder k (tprod k x ⊗ₜ[k] tprod k y) =
      tprod k (fun j : Σ _ : σ, Slot => N.deliver (k := k) x y j.1 j.2) :=
  route (fun i => (copies N.tetra i).space)
    (fun j : Σ _ : σ, Slot => ((N.simplex j.1).face (N.pos j.1) j.2).space)
    N.incidence (fun j => Face.transport k (N.matchesFace j)) x y

theorem action_apply (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg) :
    N.action h T (tprod k x ⊗ₜ[k] tprod k y) =
      ∏ u, (N.simplex u).form h (T _ _) (N.pos u) (N.deliver (k := k) x y u) := by
  rw [action, LinearMap.comp_apply, LinearEquiv.coe_coe, reorder_apply, PiTensorProduct.lift.tprod]
  rfl

/-- Evaluation of opposite tetrahedron orientations by vertical composition
and the higher trace. -/
def pairing (i : ι) : (N.tetra i).Neg →ₗ[k] (N.tetra i).Pos →ₗ[k] k :=
  (T _ _).contraction (N.tetra i).left (N.tetra i).right

variable [Fintype ι] [∀ i, FiniteDimensional k (N.tetra i).Pos]
    [∀ i, (N.pairing T i).IsPerfPair]

/-- The canonical associated state of a labelling is the global trace cup. -/
def state : N.domain k := productCup (N.pairing T)

/-- The contraction `Z(Γ)` of the global action with the canonical state. -/
def value : k := N.action h T (N.state T)

/-- The basis expansion of the contracted action on a fixed labelling.
The basis index may vary with the tetrahedron. -/
theorem value_eq_sum [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos) :
    N.value h T = ∑ a : ∀ i, κ i, ∏ u, (N.simplex u).form h (T _ _) (N.pos u)
      (N.deliver (k := k) (fun i => b i (a i))
        (fun i => (N.pairing T i).toPerfPair.symm ((b i).coord (a i))) u) := by
  rw [value, state, productCup_eq_sum _ b, map_sum]
  exact Finset.sum_congr rfl fun a _ => N.action_apply h T _ _

end Network
end CatLib.TwoCategory.StateSum.TenJ
