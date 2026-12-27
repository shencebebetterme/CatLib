/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:21:21 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.Discrepancy
public import CatLib.TwoCategory.StateSum.Pivotal.PivotalEquivalence
public import CatLib.TwoCategory.StateSum.TenJ.Colors

/-! # Normalization for a change of edge representative

Douglas–Reutter, proof of Lemma 4.1.5. A choice of equivalence of
edge labels gives a unit of the field. We compute the change of the
full edge weight, then cancel it against the cycle factors from every
higher-dimensional simplex using the link Euler characteristics.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Edge
open CategoryTheory Bicategory Gray Incidence
open scoped Classical
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (lin : TensorLinear k G)

/-- Weight with a specified object in the class, before choosing the
quotient representative. -/
def weightOf (X : B) [SimpleObject X] : k :=
  (S.dim k lin (𝟙 X) * loopDim k X * (of X).count k)⁻¹

omit [CharZero k] in
theorem weightOf_obj (x : Edge B) : weightOf k S lin x.obj = x.weight k S lin := by
  rw [weightOf, Edge.of, of_obj]
  rfl

variable {X Y : B} [SimpleObject X] [SimpleObject Y]

/-- The trace factor λ associated to an equivalence. Its inverse
is computed on the inverse strand. -/
def scale (e : Bicategory.Equivalence X Y) : kˣ :=
  ⟨S.planar.rightDim k e.hom, S.planar.rightDim k e.inv,
    Planar.rightDim_equivalence_mul_inv k S.compatible e,
    (mul_comm _ _).trans (Planar.rightDim_equivalence_mul_inv k S.compatible e)⟩

variable {S} (c : S.Circular)
include c in
/-- The loop dimension and number of colours in the component stay
fixed, while the sphere contributes the inverse square. -/
theorem weightOf_equivalence (e : Bicategory.Equivalence X Y) :
    weightOf k S lin X = (↑(scale k S e) ^ 2 : k)⁻¹ * weightOf k S lin Y := by
  have h := (componentOf_eq_iff k X Y).mp (componentOf_eq k e)
  rw [weightOf, weightOf, Edge.of, Edge.of, c.dim_equivalence_scale k lin e, h.loopDim_eq k,
    (of_eq_iff X Y).mpr ⟨e⟩, mul_assoc, mul_assoc, mul_inv, ← mul_assoc (S.dim k lin (𝟙 Y))]
  rfl

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    {x y : Incidence.Face K 1 → B} [∀ i, SimpleObject (x i)] [∀ i, SimpleObject (y i)]
    (e : ∀ i, Bicategory.Equivalence (x i) (y i))

variable (S) in
/-- Extend the edge factors to vertex sets for evaluating the local
products. Only two-element faces occur in the calculation. -/
def traceFactors (s : Finset V) : kˣ :=
  if h : s ∈ K ∧ s.card = 1 + 1 then scale k S (e ⟨s,h⟩) else 1

variable [Fintype V]
include c in
/-- The actual edge weights absorb the product of the three types of
cycle factors. This is the scalar cancellation step, independent of
the transport of associator spaces. -/
theorem cancel_weights (h : LinkEuler K) :
    let w := traceFactors k S e
    (∏ i, weightOf k S lin (x i)) *
      (↑((∏ f : Incidence.Face K 2, Incidence.triangleFactor w f) *
        (∏ t : Incidence.Face K 3, tetrahedronFactor w t)⁻¹ *
        (∏ p : Incidence.Face K 4, pentachoronFactor w p)) : k) =
      ∏ i, weightOf k S lin (y i) := by
  let w := traceFactors k S e
  have a (i : Incidence.Face K 1) : weightOf k S lin (x i) =
      ((↑(w i.val) : k) ^ 2)⁻¹ * weightOf k S lin (y i) := by
    simpa only [w, traceFactors, dite_eq_left i.property] using
      weightOf_equivalence k lin c (e i)
  have b := discrepancy_eq_one K w h
  unfold discrepancy at b
  rw [mul_assoc, mul_assoc, inv_mul_eq_one, ← mul_assoc] at b
  dsimp only
  rw [← b]
  have coe : (↑(∏ i : Incidence.Face K 1, w i.val ^ 2) : k) =
      ∏ i : Incidence.Face K 1, ↑(w i.val ^ 2) :=
    map_prod (Units.coeHom k) (fun i : Incidence.Face K 1 => w i.val ^ 2) Finset.univ
  simp only [a, Finset.prod_mul_distrib, Finset.prod_inv_distrib, coe, Units.val_pow_eq_pow_val]
  rw [mul_right_comm, inv_mul_cancel₀, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (w i.val).ne_zero

end CatLib.TwoCategory.StateSum.TenJ.Edge
