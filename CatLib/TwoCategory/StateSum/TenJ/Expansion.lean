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

/-- Complete-state action for assigned basis indices. The positive leg
of each tetrahedron receives its basis vector, the negative leg its
trace-dual, and each simplex may be closed on either side. -/
def Network.completeAction {κ : ι → Type*}
    (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos)
    (back : σ → Bool) (a : ∀ i, κ i) : k :=
  ∏ u,
    let x := N.deliver (k := k) (fun i => b i (a i))
      (fun i => (N.pairing (surface S.planar h (bends S)) i).toPerfPair.symm
        ((b i).coord (a i))) u
    let w := (N.simplex u).coupon (N.pos u) x
    scalar k G.unit (if back u then S.back w else S.front w)

end

variable [CharZero k] [FiniteSemisimple k B] {E : Type*} {T : E × E × E → Type*}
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
