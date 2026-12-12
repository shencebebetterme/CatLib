module

public import Mathlib.LinearAlgebra.Multilinear.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multilinear extension in finitely many colors

For a finite set of components `ι` and labels `L`, a coloring is a function
`c : ι → L`. A formal color is a vector `w : L → k`. Independent formal
colors on the components give the unique multilinear extension of a table
of ordinary evaluations, with the product of their coefficients as weight.

This implements the linearity convention for formal colors in the
Reshetikhin–Turaev construction. See Bakalov–Kirillov, *Lectures on
Tensor Categories and Modular Functors*, §4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.WeightedColors
open scoped Classical

variable {ι L k : Type*} [Fintype ι] [Fintype L] [CommSemiring k]

/-- Extend `v` multilinearly by weighting each coloring `c` by `∏ i, w i (c i)`. -/
def extend (v : (ι → L) → k) : MultilinearMap k (fun _ : ι => L → k) k :=
  ∑ c : ι → L, (MultilinearMap.mkPiRing k ι (v c)).compLinearMap
    (fun i => LinearMap.proj (c i))

theorem extend_apply (v : (ι → L) → k) (w : ι → L → k) :
    extend v w = ∑ c : ι → L, (∏ i, w i (c i)) * v c := by
  simp [extend, sum_apply, smul_eq_mul]

/-- Concentrate every formal color at `c i` to recover the original value `v c`. -/
@[simp] theorem extend_single (v : (ι → L) → k) (c : ι → L) :
    extend v (fun i => Pi.single (c i) (1 : k)) = v c := by
  rw [extend_apply, Finset.sum_eq_single c]
  · simp
  · intro b _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi _), zero_mul]
  · simp

/-- The universal property. The values on tuples of basis colors determine
the entire multilinear map, including the case of zero components. -/
theorem extend_eq_iff (v : (ι → L) → k) (f : MultilinearMap k (fun _ : ι => L → k) k) :
    extend v = f ↔ ∀ c : ι → L, f (fun i => Pi.single (c i) (1 : k)) = v c := by
  constructor
  · rintro rfl c
    exact extend_single v c
  · intro h
    apply MultilinearMap.pi_ext
    intro c
    apply MultilinearMap.ext_ring
    simpa only [MultilinearMap.compLinearMap_apply, LinearMap.single_apply, extend_single] using
      (h c).symm

/-- The table of ordinary evaluations and its multilinear extension contain
the same data. The inverse evaluates on the tuple of point masses. -/
def extendEquiv : ((ι → L) → k) ≃ₗ[k] MultilinearMap k (fun _ : ι => L → k) k where
  toFun := extend
  invFun f c := f (fun i => Pi.single (c i) (1 : k))
  left_inv v := funext (extend_single v)
  right_inv f := (extend_eq_iff _ _).mpr (fun _ => rfl)
  map_add' v u := (extend_eq_iff _ _).mpr (fun c => by simp)
  map_smul' a v := (extend_eq_iff _ _).mpr (fun c => by simp)

/-- A single component with color `w` is evaluated by the dot product `∑ x, w x * v(x)`. -/
theorem extend_unique [Unique ι] (v : (ι → L) → k) (w : L → k) :
    extend v (fun _ => w) = ∑ x, w x * v (fun _ => x) := by
  rw [extend_apply]
  refine Fintype.sum_equiv (Equiv.funUnique ι L) _ _ fun c => ?_
  rw [Fintype.prod_unique]
  have e : (fun _ : ι => (Equiv.funUnique ι L) c) = c :=
    funext fun i => congrArg c (Subsingleton.elim default i)
  rw [e]
  rfl

/-- The single component indexed by `Unit` has weight sum `∑ x, w x * v (fun _ => x)`. -/
@[simp] theorem extend_punit (v : (Unit → L) → k) (w : L → k) :
    extend v (fun _ => w) = ∑ x, w x * v (fun _ => x) :=
  extend_unique v w

/-- The empty family admits exactly one coloring and contributes weight `1`. -/
@[simp] theorem extend_empty [IsEmpty ι] (v : (ι → L) → k) (w : ι → L → k) :
    extend v w = v (fun i => isEmptyElim i) := by
  rw [extend_apply, Fintype.sum_unique, Fintype.prod_empty, one_mul]
  exact congrArg v (Subsingleton.elim _ _)

/-- The extension of a product on disjoint component sets factorizes.
This lets one add a split colored component to an existing evaluation. -/
theorem extend_split {κ : Type*} [Fintype κ] (v : (ι → L) → k) (u : (κ → L) → k)
    (w : ι ⊕ κ → L → k) :
    extend (fun c : ι ⊕ κ → L => v (c ∘ Sum.inl) * u (c ∘ Sum.inr)) w =
      extend v (w ∘ Sum.inl) * extend u (w ∘ Sum.inr) := by
  rw [extend_apply, extend_apply, extend_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ L) (by simp) fun c _ => ?_
  rw [Fintype.prod_sum_type]
  exact mul_mul_mul_comm _ _ _ _

end CatLib.WeightedColors
