module

public import CatLib.TwoCategory.StateSum.Pivotal.RibbonConverse
public import CatLib.TwoCategory.StateSum.TenJ.Back
public import CatLib.TwoCategory.StateSum.TenJ.Closure

/-! # Changing the evaluations in the normalized state sum

Douglas–Reutter, Definitions 3.3.8–12. The pairing used to construct
the state, the 10j forms, and the dimension factors can be changed
independently. We compare the canonical tensors before choosing bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
open scoped Classical

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} (S : Surface G)

/-- The cut condition of the state sum is the circularity used in
the pivotal calculus. -/
theorem Surface.cutIndependent_iff : S.CutIndependent ↔ S.Circular :=
  ⟨fun h => ⟨fun u => (h u).1, fun u => (h u).2⟩,
    fun c _ _ _ u => ⟨c.front_eq u, c.back_eq u⟩⟩

namespace TenJ.Geometry

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)
    {ι σ E : Type*} {T : E × E × E → Type*} [Fintype E] [∀ a, Fintype (T a)]
    (K : Geometry T ι σ)

/-- The full normalization of a colouring, with independent choices
of side and cut for every edge sphere and triangle loop. -/
def weightAt (c : Coloring G T) (edge : E → Surface.Closure)
    (tri : ∀ a, T a → Surface.Closure) : k :=
  (dimension k B)⁻¹ ^ K.vertices *
    (∏ e, (scalar k G.unit (S.evaluate (𝟙 (𝟙 (c.1 e).obj)) (edge e)) *
      loopDim k (c.1 e).obj * (c.1 e).count k)⁻¹) *
    ∏ a, ∏ j : T a, scalar k G.unit (S.evaluate (𝟙 (c.2 a j).rep) (tri a j))

theorem weightAt_eq (h : S.FourClosures) (c : Coloring G T)
    (edge : E → Surface.Closure) (tri : ∀ a, T a → Surface.Closure) :
    K.weightAt S k c edge tri = K.weight k S lin c.1 c.2 := by
  simp only [weightAt, S.evaluate_eq h]
  rfl

variable [Fintype ι] [Fintype σ]

/-- Compute the partition function entirely with back traces, including
the canonical tensor on every shared tetrahedron. -/
theorem partition_back (hs : S.Spherical) :
    letI := colorFintype k G T
    K.partition k S lin = ∑ c : Coloring G T,
      K.weightAt S k c (fun _ => .backCup) (fun _ _ => .backCup) *
        (K.network G c.1 c.2).backValue S lin := by
  let := colorFintype k G T
  simp only [partition, term, Network.backValue_eq_frontValue S lin _ hs, Network.amplitude,
    weightAt, Surface.evaluate, ← S.spherical_iff.mp hs]
  rfl

/-- Use the open surface ribbon law to change independently all
dimension factors, canonical tetrahedron pairings and signed simplex
forms. On tetrahedra and 4-simplices `true` selects the back trace. -/
theorem partition_ribbon {d : S.FoldAdjoints} (r : d.SurfaceRibbon)
    (m : S.MateCoherence) (w : S.InvolutiveFolds) (n : S.Nested)
    (edge : Coloring G T → E → Surface.Closure)
    (tri : Coloring G T → ∀ a, T a → Surface.Closure)
    (face : Coloring G T → ι → Bool) (cell : Coloring G T → σ → Bool) :
    letI := colorFintype k G T
    K.partition k S lin = ∑ c : Coloring G T,
      K.weightAt S k c (edge c) (tri c) *
        (K.network G c.1 c.2).mixedValue S lin (face c) (cell c) := by
  let := colorFintype k G T
  have all : S.FourClosures := (r.traceData m w n).fourClosures k lin
    (FinitePresemisimple.decomposition (k := k)) (FinitePresemisimple.finiteSimples (k := k))
  have hs := (S.fourClosures_iff_spherical_and_cut.mp all).1
  simp only [partition, term, K.weightAt_eq S k lin all, Network.mixedValue_eq_amplitude S lin _ hs]

end TenJ.Geometry
end CatLib.TwoCategory.StateSum
