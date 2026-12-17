/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:10:52 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.DimensionPivotal
public import CatLib.TwoCategory.StateSum.TenJ.Resolution

/-! # Douglas–Reutter B.6 and B.7 in the notation of the paper

Unpack the intermediate labels, the normalization and the trace-dual
basis in the total factorization formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Surface.PivotalTraceData
open CategoryTheory Bicategory Gray TenJ
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {S : Surface G}
  (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [FinitePresemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)
  {A D : B} (t : S.PivotalTraceData) [Fintype (Edge B)]
  [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ D))]
  [∀ x : Edge B, Fintype (SimpleClass (A ⟶ x.obj))]

include t

/-- Corollary B.6, with one sum for each of the three labels. -/
theorem factor_dimension (f : A ⟶ D) :
    ∑ x : Edge B, ∑ g : SimpleClass (x.obj ⟶ D), ∑ h : SimpleClass (A ⟶ x.obj),
      (Module.finrank k ((h.rep ≫ g.rep) ⟶ f) : k) * S.dim k lin g.rep * S.dim k lin h.rep /
        x.denominator k S lin = S.dim k lin f := by
  rw [← t.circular.factor_dimension k lin f, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  simp only [Factor.coefficient, Factor.composite, Edge.denominator, Edge.weight, div_eq_mul_inv]
  ac_rfl

local notation "Paths" => Factor (Edge.obj (B := B)) A D

/-- Corollary B.7, with arbitrary bases and their trace duals. The
outer sum runs over triples `p = (x, g, h)`. -/
theorem total_factorization (f : A ⟶ D)
    {ι : Paths → Type*} [∀ p, Fintype (ι p)]
    (b : ∀ p : Paths, Module.Basis (ι p) k (p.composite ⟶ f)) :
    let : ∀ p : Paths, ((S.trace k lin A D).contraction p.composite f).IsPerfPair :=
      fun p => S.strandPerfect k lin p.composite f
    ∑ p : Paths, (S.dim k lin p.2.1.rep * S.dim k lin p.2.2.rep / p.1.denominator k S lin) •
      (∑ j, ((S.trace k lin A D).contraction p.composite f).toPerfPair.symm
        ((b p).coord j) ≫ b p j) = 𝟙 f := by
  refine Eq.trans ?_ (t.circular.total_factorization k lin f b)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [div_eq_mul_inv, mul_comm _ (_ : k)⁻¹, ← mul_assoc]
  rfl

end CatLib.TwoCategory.StateSum.Surface.PivotalTraceData
