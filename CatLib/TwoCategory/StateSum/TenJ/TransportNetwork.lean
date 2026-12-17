/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:01:39 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.TransportFace

/-! # Invariance of the categorical 10j contraction

Douglas–Reutter, §4.1.1. On an incidence diagram the two occurrences
of each tetrahedron have to carry the same change of representatives.
The changes preserve both the action and the contraction with the
canonical state.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t

variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}


namespace Network
variable {ι σ : Type*} (N : Network G ι σ)

/-- The same change is used on both signs of a tetrahedron. -/
def changeCopies (d : ∀ i, (N.tetra i).Change) (i : ι ⊕ ι) :
    (copies N.tetra i).tetra.Change :=
  Sum.rec (motive := fun i => (copies N.tetra i).tetra.Change) d d i

/-- Triangle changes in every simplex, agreeing on the full comparisons
at the two occurrences of each tetrahedron. -/
structure Change where
  tetra : ∀ i, (N.tetra i).Change
  simplex : ∀ u, (N.simplex u).Change
  compatible (j : Σ _ : σ, Slot) :
    HEq (N.changeCopies tetra (N.incidence j)) ((simplex j.1).slot (N.pos j.1) j.2)

namespace Change
variable {N} (d : Change N)

theorem occurrence (i : ι ⊕ ι) :
    copies (fun i => (d.tetra i).target) i =
      (copies N.tetra i).change (N.changeCopies d.tetra i) := by
  cases i <;> rfl

/-- Preserve the oriented incidence data and update all triangle labels. -/
def target : Network G ι σ where
  tetra i := (d.tetra i).target
  simplex u := (d.simplex u).target
  pos := N.pos
  incidence := N.incidence
  matchesFace j := (d.occurrence _).trans
    ((Face.congr_change (N.matchesFace j) (d.compatible j)).trans ((d.simplex j.1).restrict _ _))

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)]

variable (k) in
private theorem copies_eq (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg)
    (j : ι ⊕ ι) :
    Sum.rec (motive := fun i => (copies d.target.tetra i).space)
      (fun i => (d.tetra i).pos k (x i)) (fun i => (d.tetra i).neg k (y i)) j =
    Face.transport k (d.occurrence j).symm
      ((copies N.tetra j).lift k (N.changeCopies d.tetra j)
        (Sum.rec (motive := fun i => (copies N.tetra i).space) x y j)) := by
  cases j <;> rfl

private theorem transport_comp {f g l : Face G} (p : f = g) (q : g = l) (x : f.space) :
    Face.transport k (p.trans q) x = Face.transport k q (Face.transport k p x) := by
  subst g l
  rfl

variable (k) in
theorem deliver (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg) (u : σ) :
    d.target.deliver (k := k) (fun i => (d.tetra i).pos k (x i))
        (fun i => (d.tetra i).neg k (y i)) u =
      fun j => (d.simplex u).send k (N.pos u) j (N.deliver (k := k) x y u j) := by
  funext j
  unfold Network.deliver
  rw [d.copies_eq k]
  let v := Sum.rec (motive := fun i => (copies N.tetra i).space) x y (N.incidence ⟨u,j⟩)
  have e := Face.natural (k := k) (N.matchesFace ⟨u,j⟩) (d.compatible ⟨u,j⟩) v
  erw [← transport_comp]
  change Face.transport k ((Face.congr_change (N.matchesFace ⟨u,j⟩) (d.compatible ⟨u,j⟩)).trans
    ((d.simplex u).restrict _ _)) _ = _
  erw [transport_comp (Face.congr_change (N.matchesFace ⟨u,j⟩) (d.compatible ⟨u,j⟩)) ((d.simplex u).restrict _ _),e]
  rfl

variable [LocallyLinear k B] (h : TensorLinear k G)
    (T : ∀ X Y : B, CyclicTrace k (X ⟶ Y) k) [Fintype σ]

/-- The global 10j action on every decomposable boundary state. -/
theorem action (e : ∀ u, (d.simplex u).Lift)
    (x : ∀ i, (N.tetra i).Pos) (y : ∀ i, (N.tetra i).Neg) :
    (∏ u, (d.target.simplex u).form h (T _ _) (d.target.pos u)
      (d.target.deliver (k := k) (fun i => (d.tetra i).pos k (x i))
        (fun i => (d.tetra i).neg k (y i)) u)) =
    ∏ u, (N.simplex u).form h (T _ _) (N.pos u) (N.deliver (k := k) x y u) := by
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [d.deliver k]
  exact (d.simplex u).form h (T _ _) (e u) _ _

variable [Fintype ι] [∀ i, FiniteDimensional k (N.tetra i).Pos]
    [∀ i, (N.pairing T i).IsPerfPair] [∀ i, FiniteDimensional k (d.target.tetra i).Pos]
    [∀ i, (d.target.pairing T i).IsPerfPair]

/-- The full contraction is independent of the compatible choice of
triangle representatives, for any cyclic traces giving perfect pairings. -/
theorem value (e : ∀ u, (d.simplex u).Lift) :
    d.target.value h T = N.value h T := by
  let b := fun i => Module.finBasis k (N.tetra i).Pos
  let b' := fun i => (b i).map ((d.tetra i).pos k)
  rw [d.target.value_eq_sum h T b',N.value_eq_sum h T b]
  refine Finset.sum_congr rfl fun a _ => ?_
  have dual (i : ι) :
      (d.target.pairing T i).toPerfPair.symm ((b' i).coord (a i)) =
        (d.tetra i).neg k ((N.pairing T i).toPerfPair.symm ((b i).coord (a i))) := by
    apply (d.target.pairing T i).toPerfPair.injective
    rw [LinearEquiv.apply_symm_apply]
    ext v
    obtain ⟨u,rfl⟩ := ((d.tetra i).pos k).surjective v
    let v := (N.pairing T i).toPerfPair.symm ((b i).coord (a i))
    refine Eq.trans ?_ ((d.tetra i).pairing (T _ _) u v).symm
    change _ = ((N.pairing T i).toPerfPair v) u
    rw [show (N.pairing T i).toPerfPair v = _ from LinearEquiv.apply_symm_apply _ _]
    simp [b',Module.Basis.coord_apply]
  simp_rw [dual]
  exact d.action h T e _ _

end Change
end Network
end CatLib.TwoCategory.StateSum.TenJ
