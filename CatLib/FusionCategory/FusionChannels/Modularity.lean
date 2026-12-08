module

public import CatLib.FusionCategory.FusionChannels.LineProduct
public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # Computing modularity on fusion channels

Closing each summand of a double crossing gives its two exchange phases times
the ribbon dimension of its output line. Reindexing by the simple lines then
identifies the determinant of this explicit matrix with the categorical one.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CatLib

/-- The ribbon trace of monodromy depends only on the isomorphism classes of
the two objects. -/
theorem RibbonStructure.trace_doubleBraiding_iso {C : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] (r : RibbonStructure C) {X Y X' Y' : C}
    (e : X ≅ X') (f : Y ≅ Y') :
    r.trace (doubleBraiding X Y).hom = r.trace (doubleBraiding X' Y').hom := by
  have h := r.trace_conjugate ((e ⊗ᵢ f).symm) (doubleBraiding X' Y').hom
  simpa [doubleBraiding, Category.assoc] using h

namespace FusionChannels.Recoupling

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {N : FusionChannels I}
variable (A : N.Recoupling k) [BraidedCategory A.Space] [RigidCategory A.Space]

/-- The trace of the double crossing of two lines, as an endomorphism of the
tensor unit. The sum ranges over all output labels, with zero exchange coefficients
on forbidden channels. -/
theorem trace_doubleBraiding_line (r : RibbonStructure A.Space) (R : I → I → I → k)
    (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (crossing : ∀ X Y : A.Space, (β_ X Y).hom = N.crossingHom R X Y)
    (Rzero : ∀ a b c, ¬ N.allows a b c → R a b c = 0)
    (dimension : I → k)
    (lineTrace : ∀ a, (r.trace (𝟙 (show A.Space from GradedVec.line k a))).asHom =
      dimension a • 𝟙 _) (a b : I) :
    (r.trace (doubleBraiding (show A.Space from GradedVec.line k a)
      (show A.Space from GradedVec.line k b)).hom).asHom =
      (∑ c, R a b c * R b a c * dimension c) • 𝟙 _ := by
  let L : I → A.Space := GradedVec.line k
  let proj (c : I) : L a ⊗ L b ⟶ L c := N.lineProj a b c
  let incl (c : I) : L c ⟶ L a ⊗ L b := N.lineIncl a b c
  have decompose : (doubleBraiding (L a) (L b)).hom =
      ∑ c, (R a b c * R b a c) • (proj c ≫ incl c) := by
    dsimp only [doubleBraiding, Iso.trans_hom]
    rw [crossing, crossing]
    exact N.crossing_line_decomposition symm R a b
  change r.traceLinear k (L a ⊗ L b) _ = _
  rw [decompose, map_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_smul]
  change _ • (r.trace (proj c ≫ incl c)).asHom = _
  have restrict : incl c ≫ proj c = if N.allows a b c then 𝟙 (L c) else 0 :=
    N.lineIncl_proj a b c
  rw [r.trace_cyclic, restrict]
  by_cases h : N.allows a b c
  · rw [ite_eq_left h, lineTrace, smul_smul]
  · simp [Rzero a b c h]

/-- The S entry for two isomorphism classes can be computed on any chosen simple
representatives. -/
theorem sMatrix_of_lines (r : RibbonStructure A.Space) (a b : I) :
    r.sMatrix k (GradedVec.simpleClassEquiv k a) (GradedVec.simpleClassEquiv k b) =
      (TensorCategory.unitEndEquiv (C := A.Space) (k := k)).symm
        (r.trace (doubleBraiding (show A.Space from GradedVec.line k a)
          (show A.Space from GradedVec.line k b)).hom) := by
  unfold RibbonStructure.sMatrix
  congr 1
  apply r.trace_doubleBraiding_iso
    (SimpleClass.repOfIso (GradedVec.line k a)) (SimpleClass.repOfIso (GradedVec.line k b))

variable (r : RibbonStructure A.Space) (R : I → I → I → k)
  (symm : ∀ a b c, N.allows a b c = N.allows b a c)
  (crossing : ∀ X Y : A.Space, (β_ X Y).hom = N.crossingHom R X Y)
  (Rzero : ∀ a b c, ¬ N.allows a b c → R a b c = 0)
  (dimension : I → k)
  (lineTrace : ∀ a, (r.trace (𝟙 (show A.Space from GradedVec.line k a))).asHom = dimension a • 𝟙 _)
  (S : Matrix I I k) (entries : ∀ a b, S a b = ∑ c, R a b c * R b a c * dimension c)

include symm crossing Rzero lineTrace entries

/-- Indexing the categorical S-matrix by the degrees of the simple lines gives the
explicit matrix of traces of the two exchange phases on each fusion channel. -/
theorem sMatrix_eq_of_line_traces :
    (r.sMatrix k).submatrix (show I ≃ SimpleClass A.Space from GradedVec.simpleClassEquiv k)
      (show I ≃ SimpleClass A.Space from GradedVec.simpleClassEquiv k) = S := by
  ext a b
  change r.sMatrix k (GradedVec.simpleClassEquiv k a) (GradedVec.simpleClassEquiv k b) = S a b
  rw [A.sMatrix_of_lines, entries]
  apply (TensorCategory.unitEndEquiv (C := A.Space) (k := k)).symm_apply_eq.mpr
  apply End.ext
  exact A.trace_doubleBraiding_line r R symm crossing Rzero dimension lineTrace a b

/-- A nonsingular S-matrix computed on the homogeneous lines makes the ribbon
fusion category modular in the sense of EGNO Definition 8.13.4. -/
theorem isModular_of_line_traces
    (nondegenerate : S.det ≠ 0) : r.IsModular k := by
  classical
  let e : I ≃ SimpleClass A.Space := GradedVec.simpleClassEquiv k
  have hS : (r.sMatrix k).submatrix e e = S :=
    A.sMatrix_eq_of_line_traces r R symm crossing Rzero dimension lineTrace S entries
  let : Finite (SimpleClass A.Space) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass A.Space)
  change (r.sMatrix k).det ≠ 0
  rw [← Matrix.det_submatrix_equiv_self e (r.sMatrix k), hS]
  exact nondegenerate

end FusionChannels.Recoupling
end CatLib
