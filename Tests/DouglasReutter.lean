import CatLib.TwoCategory.StateSum

/-! # Douglas–Reutter, independent client and axiom checks -/

noncomputable section
open CategoryTheory Bicategory CatLib CatLib.TwoCategory Gray
open CatLib.TwoCategory.StateSum CatLib.TwoCategory.StateSum.TenJ
open scoped Classical TensorProduct _root_.DirectSum

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
  {k : Type*} [Field k] [IsAlgClosed k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  (lin : TensorLinear k G)

section Pentagon
variable [LocallyFiniteSemisimple k B] (s : Simplex G) [Fintype s.ShortLabel]

-- A pure tensor survives changing the planar data between sewing and cutting.
example (P Q : Planar B) (i : s.ShortLabel) (u : (s.with024 i.rep).q0234.Pos)
    (v : (s.with024 i.rep).q0124.Pos) :
    (s.shortSide k Q).symm ((s.with024 i.rep).a0234.map u ≫ (s.with024 i.rep).a0124.map v) =
      DirectSum.lof k _ _ i (u ⊗ₜ[k] v) := by
  rw [← s.shortSide_single k P, s.shortSide_eq P Q, LinearEquiv.symm_apply_apply]

-- Expand three positive face vectors, then sew with an independent choice of bends.
example (P Q : Planar B) (i : s.LongLabel) (a : (s.with13 i).q0123.Pos)
    (b : (s.with13 i).q0134.Pos) (c : (s.with13 i).q1234.Pos) :
    s.shortSide k Q (s.reassociate lin P
      (DirectSum.lof k _ _ i (a ⊗ₜ[k] (b ⊗ₜ[k] c)))) =
        (s.with13 i).a0123.map a ≫ (s.with13 i).a0134.map b ≫ (s.with13 i).a1234.map c := by
  rw [s.reassociate_eq lin P Q, s.shortSide_reassociate, s.longSide_single]

end Pentagon

section Dimension
variable [CharZero k] [FinitePresemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (t : S.PivotalTraceData)
    (A D : B) [Fintype (Edge B)] [∀ x : Edge B, Fintype (SimpleClass (x.obj ⟶ D))]
    [∀ x : Edge B, Fintype (SimpleClass (A ⟶ x.obj))]

include t

-- Use B.6 with the reciprocal edge weight of Definition 3.3.12.
example (f : A ⟶ D) :
    ∑ x : Edge B, ∑ g : SimpleClass (x.obj ⟶ D), ∑ h : SimpleClass (A ⟶ x.obj),
      (Module.finrank k ((h.rep ≫ g.rep) ⟶ f) : k) * S.dim k lin g.rep *
        S.dim k lin h.rep * x.weight k S lin = S.dim k lin f := by
  simpa only [div_eq_mul_inv, Edge.denominator, Edge.weight] using
    t.factor_dimension k lin f

-- Use B.7 without a simplicity assumption on the boundary strand.
local notation "Paths" => Factor (Edge.obj (B := B)) A D

example (f : A ⟶ D) {ι : Paths → Type*} [∀ p, Fintype (ι p)]
    (b : ∀ p : Paths, Module.Basis (ι p) k (p.composite ⟶ f)) (u : f ⟶ f) :
    let : ∀ p : Paths, ((S.trace k lin A D).contraction p.composite f).IsPerfPair :=
      fun p => S.strandPerfect k lin p.composite f
    ∑ p : Paths, Factor.coefficient S k lin (fun x : Edge B => x.weight k S lin) p •
      (u ≫ (S.trace k lin A D).bubble (b p)) = u := by
  have e := congrArg (fun v => u ≫ v) (t.circular.total_factorization k lin f b)
  simpa only [Category.comp_id, Preadditive.comp_sum, Linear.comp_smul] using e

end Dimension

#print axioms Geometry.partition_pivotal
#print axioms Network.Change.action_comp_boundary
#print axioms Network.Change.frontValue
#print axioms Geometry.partition_change
#print axioms Gray.MonoidStructure.mate_interchanger
#print axioms Simplex.shortSide_single
#print axioms Simplex.shortSide_inverse
#print axioms Simplex.reassociate_eq
#print axioms Simplex.reassociate_zPos
#print axioms Simplex.shortSide_zNeg
#print axioms CyclicTrace.cut_transpose
#print axioms Surface.PivotalTraceData.precomposition
#print axioms Surface.PivotalTraceData.incoming
#print axioms Surface.PivotalTraceData.fusion
#print axioms Surface.PivotalTraceData.factor_dimension
#print axioms Surface.PivotalTraceData.total_factorization
#print axioms Surface.Circular.sew_factorization
