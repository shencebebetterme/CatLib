/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:14:56 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Colors
public import CatLib.TwoCategory.StateSum.TenJ.Geometry

/-! # The finite normalized Douglas–Reutter state sum

Definition 3.3.12 in Douglas–Reutter, *Fusion 2-categories and a
state-sum invariant for 4-manifolds* (https://arxiv.org/abs/1812.11933).
The input is a finite incidence array. Its edge and triangle colourings
are enumerated internally, as are the multiplicity correction and all
three kinds of dimensions. The partition function here is defined before
any assertion of invariance under changes of the array.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] [∀ X Y : B, Abelian (X ⟶ Y)]
    {E : Type*} {T : E × E × E → Type*} {ι σ : Type*}

section Labels
variable (G : MonoidStructure B) (x : E → Edge B)

/-- Allowed labels of a triangle of boundary `(a,b,c)` are the
simple classes of `x a ⊗ x b ⟶ x c`. -/
abbrev Triangle (a : E × E × E) :=
  SimpleClass (G.obj (x a.1).obj (x a.2.1).obj ⟶ (x a.2.2).obj)

/-- All compatible choices of triangle labels once the edges are fixed. -/
abbrev Extension (T : E × E × E → Type*) := ∀ a, T a → Triangle G x a

/-- The complete skeletal labellings of the 2-skeleton. -/
abbrev Coloring (T : E × E × E → Type*) := Σ x : E → Edge B, Extension G x T

/-- Substitute the chosen representatives in the incidence diagram. -/
def Geometry.network (K : Geometry T ι σ) (f : Extension G x T) : Network G ι σ :=
  K.label G (fun e => (x e).obj) (fun a j => (f a j).rep)

end Labels

variable (k : Type t) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B] {G : MonoidStructure B}

section Enumeration
variable (G : MonoidStructure B) (x : E → Edge B)

/-- The list of simple triangle colours uses finite abelian hom categories. -/
@[instance_reducible] def triangleFintype (a : E × E × E) : Fintype (Triangle G x a) := by
  let := LocallyFiniteSemisimple.finite (k := k)
    (G.obj (x a.1).obj (x a.2.1).obj) (x a.2.2).obj
  exact @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k))

variable [Fintype E] [∀ a, Fintype (T a)]

/-- Finite dependent product over every triangle, allowing empty factors. -/
@[instance_reducible] def extensionFintype (T : E × E × E → Type*) [∀ a, Fintype (T a)] :
    Fintype (Extension G x T) := by
  let := triangleFintype k G x
  infer_instance

/-- All colourings come from a finite sum of finite fibres. -/
@[instance_reducible] def colorFintype (T : E × E × E → Type*) [∀ a, Fintype (T a)] :
    Fintype (Coloring G T) := by
  let := Edge.fintype k (B := B)
  let := fun x : E → Edge B => extensionFintype k G x T
  infer_instance

end Enumeration

variable [IsAlgClosed k] [CharZero k] [SimpleObject G.unit] (S : Surface G)
    (h : TensorLinear k G) [Fintype E] [∀ a, Fintype (T a)]

/-- Simple 1-morphisms contribute their categorical dimensions. -/
def triangleFactor (x : E → Edge B) (f : Extension G x T) : k :=
  ∏ a, ∏ j : T a, (S.trace k h _ _).tr (f a j).rep (𝟙 _)

omit [CharZero k] in
theorem triangleFactor_ne_zero (x : E → Edge B) (f : Extension G x T) :
    triangleFactor k S h x f ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  exact S.planar.dimension_ne_zero k h (S.positive _) (f a j).rep

namespace Geometry
variable (K : Geometry T ι σ)

/-- The normalization `dim(B)⁻¹` per vertex times all edge and triangle weights. -/
def weight (x : E → Edge B) (f : Extension G x T) : k :=
  (dimension k B)⁻¹ ^ K.vertices * (∏ e, (x e).weight k S h) * triangleFactor k S h x f

/-- Every local normalization is nonzero. A vanishing summand must
therefore come from the contracted 10j action. -/
theorem weight_ne_zero (x : E → Edge B) (f : Extension G x T) :
    K.weight k S h x f ≠ 0 := by
  let : Nonempty (Components k B) := ⟨componentOf k G.unit⟩
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (dimension_ne_zero k B)))
    (Finset.prod_ne_zero_iff.mpr fun e _ => (x e).weight_ne_zero k S h))
      (triangleFactor_ne_zero k S h x f)

variable [Fintype ι] [Fintype σ]

/-- The contribution of a fixed colouring with the canonical state inserted. -/
def term (x : E → Edge B) (f : Extension G x T) : k :=
  K.weight k S h x f * (K.network G x f).amplitude S h

theorem term_eq_zero_iff (x : E → Edge B) (f : Extension G x T) :
    K.term k S h x f = 0 ↔ (K.network G x f).amplitude S h = 0 := by
  rw [term, mul_eq_zero, or_iff_right (K.weight_ne_zero k S h x f)]

/-- Definition 3.3.12. The sum over the entire finite skeletal colouring space. -/
def partition : k :=
  letI := colorFintype k G T
  ∑ c : Coloring G T, K.term k S h c.1 c.2

omit [CharZero k] in
/-- Sum over extensions of each edge labelling before applying its edge
weights. The scalar per vertex can be pulled outside both sums. -/
theorem partition_factor :
    letI := Edge.fintype k (B := B)
    letI := fun x : E → Edge B => extensionFintype k G x T
    K.partition k S h = (dimension k B)⁻¹ ^ K.vertices * ∑ x : E → Edge B,
      (∏ e, (x e).weight k S h) * ∑ f : Extension G x T,
        triangleFactor k S h x f * (K.network G x f).amplitude S h := by
  let := Edge.fintype k (B := B)
  let := fun x : E → Edge B => extensionFintype k G x T
  unfold partition
  rw [Fintype.sum_sigma]
  simp only [term, weight, Finset.mul_sum, mul_assoc]

end Geometry
end CatLib.TwoCategory.StateSum.TenJ

namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray

/-- The surface supplies the object duals in the prefusion hypothesis
of Douglas–Reutter, Definition 3.3.12. -/
theorem Surface.isPrefusion {B : Type*} [Bicategory B] [Strict B]
    {G : MonoidStructure B} (S : Surface G) {k : Type*} [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G) :
    IsPrefusion k G :=
  IsPrefusion.ofDuals inferInstance lin S.hasDuals inferInstance

end CatLib.TwoCategory.StateSum
