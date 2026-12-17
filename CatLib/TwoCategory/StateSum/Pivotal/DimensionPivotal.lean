/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:09:11 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.DimensionFusion
public import CatLib.TwoCategory.StateSum.Pivotal.Automatic

/-! # Douglas–Reutter B.3–B.5 for pivotal data

We use the notation `d(X) = dim(X) * dim(End(X)) * n(X)`. These formulas
are stated with the division *inside* the sum as in the paper. In B.5
automatic sphericality supplies equality of the two surface evaluations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray TenJ
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {S : Surface G} (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [FinitePresemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)

/-- The denominator `d(X)` of a simple region in Douglas–Reutter, Appendix B. -/
def TenJ.Edge.denominator (S : Surface G) (lin : TensorLinear k G) (x : Edge B) : k :=
  x.sphere k S lin * loopDim k x.obj * x.count k

theorem TenJ.Edge.denominator_ne_zero (x : Edge B) : x.denominator k S lin ≠ 0 := by
  intro h
  exact x.weight_ne_zero k S lin ((congrArg Inv.inv h).trans inv_zero)

namespace Surface.PivotalTraceData
variable (t : S.PivotalTraceData) [Fintype (Edge B)]
include t

/-- Proposition B.3 for a pivotal prefusion 2-category. -/
theorem precomposition {A Y : B} (f : A ⟶ Y)
    [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ A))] :
    ∑ x : Edge B, ∑ g : SimpleClass (x.obj ⟶ A),
      S.dim k lin g.rep * S.dim k lin (g.rep ≫ f) / x.denominator k S lin =
        S.dim k lin f := by
  simpa only [div_eq_mul_inv, Finset.sum_mul, Edge.denominator, Edge.weight] using
    t.circular.precomposition k lin f

/-- Corollary B.4 for any region, including a direct sum of regions. -/
theorem incoming (A : B) [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ A))] :
    ∑ x : Edge B, ∑ g : SimpleClass (x.obj ⟶ A),
      S.dim k lin g.rep ^ 2 / x.denominator k S lin = S.dim k lin (𝟙 A) := by
  simpa only [div_eq_mul_inv, Finset.sum_mul, Edge.denominator, Edge.weight] using
    t.circular.incoming k lin A

/-- Corollary B.5. The only extra convention relative to the pivotal
trace package is the identification of opposite folds under object
dual involutivity (Definition 2.2.4 C7). -/
theorem fusion (d : S.InvolutiveFolds) (A : B) [SimpleObject A]
    [∀ x y : Edge B, Fintype (SimpleClass (G.obj x.obj y.obj ⟶ A))] :
    ∑ x : Edge B, ∑ y : Edge B, ∑ i : SimpleClass (G.obj x.obj y.obj ⟶ A),
      S.dim k lin i.rep ^ 2 /
        (S.dim k lin (𝟙 A) * x.denominator k S lin * y.denominator k S lin) =
          dimension k B := by
  have hs := t.spherical k lin (FinitePresemisimple.decomposition (k := k))
    (FinitePresemisimple.finiteSimples (k := k))
  rw [← d.fusion t.nested t.circular k lin hs A]
  simp only [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  have rearrange (a b c d : k) : a / (b * c * d) = a * d⁻¹ * c⁻¹ / b := by
    simp only [div_eq_mul_inv, mul_inv]
    ac_rfl
  exact rearrange _ _ _ _

end Surface.PivotalTraceData
end CatLib.TwoCategory.StateSum
