/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:16:04 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Partition

/-! # The normalized contraction in local coordinates

Expand the entire partition function over skeletal edge labels,
triangle labels and tetrahedral basis elements. Neither the bases nor
the choice of front or back closure at each 4-simplex affects this sum
under the sphericality test.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    {ι σ : Type*} [Fintype ι] [Fintype σ]
    (k : Type t) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [SimpleObject G.unit]
    (S : Surface G) (h : TensorLinear k G)

section
variable [LocallyFiniteSemisimple k B] (N : Network G ι σ)

/-- Deliver each basis vector and its front trace-dual to the two
tetrahedron occurrences. Only the final closure of the resulting
coupon depends on `close`. -/
def Network.actionWith {κ : ι → Type*}
    (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos)
    (close : ∀ u : σ, ((N.simplex u).start ⟶ (N.simplex u).start) → (𝟙 G.unit ⟶ 𝟙 G.unit))
    (a : ∀ i, κ i) : k :=
  ∏ u,
    let x := N.deliver (k := k) (fun i => b i (a i))
      (fun i => (N.pairing (surface S.planar h (bends S)) i).toPerfPair.symm
        ((b i).coord (a i))) u
    scalar k G.unit (close u ((N.simplex u).coupon (N.pos u) x))

/-- Complete-state action with a choice of front or back source
closure at each simplex. -/
def Network.completeAction {κ : ι → Type*}
    (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos)
    (back : σ → Bool) (a : ∀ i, κ i) : k :=
  N.actionWith k S h b (fun u w => if back u then S.back w else S.front w) a

end

variable [CharZero k] [FinitePresemisimple k B] {E : Type*} {T : E × E × E → Type*}
    [Fintype E] [∀ a, Fintype (T a)] (K : Geometry T ι σ)

/-- State sum in arbitrary dependent bases and with arbitrary choices of
front or back source closure. Inner sums are over all complete states above a fixed
colouring. The left side has no basis or closure parameter. -/
theorem Geometry.partition_expansion (hs : S.Spherical)
    {κ : Coloring G T → ι → Type*} [∀ c i, Fintype (κ c i)]
    (b : ∀ c i, Module.Basis (κ c i) k ((K.network G c.1 c.2).tetra i).Pos)
    (back : Coloring G T → σ → Bool) :
    letI := colorFintype k G T
    K.partition k S h = ∑ c : Coloring G T, ∑ a : ∀ i, κ c i,
      K.weight k S h c.1 c.2 * (K.network G c.1 c.2).completeAction k S h (b c) (back c) a := by
  let := colorFintype k G T
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, Geometry.term, Network.amplitude_eq_sum S h _ hs (back c) (b c)]
  rfl

end CatLib.TwoCategory.StateSum.TenJ
