/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:40:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveTrace

/-! # Measuring a natural endomorphism through a projective probe -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveTrace
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} [Category.{u} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]

open FiniteCopower ProjectiveEvaluation
attribute [local instance] Abelian.hasFiniteBiproducts
variable (P : SimpleProjectiveCovers C)
local notation "J" => SimpleClass C
local notation "U" => 𝟙_ (RightExactLinearFunctor k C C)

variable {k P} (T : SymmetricForm k P) (i j : SimpleClass C)
local notation "Q" => SimpleProjectiveCovers.obj P i
local notation "W" => SimpleProjectiveCovers.obj P j
local notation "Pr" => probe k (Q) (Q)

/-- Read out the trace on one projective after composition with a test endomorphism. -/
def test (b : W ⟶ W) : (U ⟶ U) →ₗ[k] k where
  toFun z := T.tr j (z.hom.app (W) ≫ b)
  map_add' z w := by
    change T.tr j ((z.hom.app (W) + w.hom.app (W)) ≫ b) = _
    rw [Preadditive.add_comp,map_add]
  map_smul' r z := by
    change T.tr j ((r • z.hom.app (W)) ≫ b) = _
    rw [Linear.smul_comp,map_smul]; rfl

def measure : (U ⟶ U) →ₗ[k] (J → k) := LinearMap.pi fun j => test T j (𝟙 (P.obj j))

/-- Resolving the identity of the copower by a basis produces the
ordinary trace on Hom(Pᵢ,Pⱼ). -/
theorem test_probe (q : U ⟶ Pr) (b : W ⟶ W) :
    test T j b (q ≫ evaluate (P := P) i) = LinearMap.trace k _ (sandwich k (residue T i q) b) := by
  let B := Module.finBasis k (Q ⟶ W)
  let u := (evaluate (k := k) (P := P) i).hom.app (W)
  let r := q.hom.app (W)
  have e : r ≫ u = ∑ l, (T.duality i (W)).symm (B.coord l) ≫ residue T i q ≫ B l := by
    calc
      _ = r ≫ (𝟙 (obj k (Q ⟶ W) (Q))) ≫ u := by erw [id_comp]
      _ = _ := by
        rw [← total k (Q ⟶ W) (Q) B,Preadditive.sum_comp,Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have col : ι k (Q ⟶ W) (Q) (B l) ≫ u = B l := column_evaluate i (W) _
        have row : r ≫ π k (Q ⟶ W) (Q) (B.coord l) =
            (T.duality i (W)).symm (B.coord l) ≫ residue T i q := by
          have t := component T i q ((T.duality i (W)).symm (B.coord l))
          rw [proj,LinearEquiv.apply_symm_apply] at t
          exact t
        rw [assoc,col,← assoc,row,assoc]
  change T.tr j ((r ≫ u) ≫ b) = _
  rw [e,Preadditive.sum_comp,map_sum,LinearMap.trace_eq_matrix_trace k B,Matrix.trace]
  refine Finset.sum_congr rfl fun l _ => ?_
  let f := (T.duality i (W)).symm (B.coord l)
  have t := T.eval i (W) f (sandwich k (residue T i q) b (B l))
  rw [show T.duality i (W) f = B.coord l from LinearEquiv.apply_symm_apply _ _] at t
  rw [assoc,assoc,T.cyclic,Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact t.symm

omit [FiniteAbelianCategory k C] in
theorem test_ext (f : W ⟶ W) (h : ∀ b, T.tr j (f ≫ b) = 0) : f = 0 := by
  apply (T.duality j (W)).injective
  rw [map_zero]
  apply LinearMap.ext
  intro b
  rw [T.eval,T.cyclic,h]
  rfl

theorem measure_coevaluate (j : SimpleClass C) :
    measure T (coevaluate T i ≫ evaluate (P := P) i) j = (P.cartan k j i : k) := by
  change test T j _ _ = _
  rw [test_probe,residue_coevaluate,trace_id]
  rfl

variable [IsAlgClosed k]

theorem measure_probe (q : U ⟶ Pr) :
    ∃ r : k, ∀ j, measure T (q ≫ evaluate (P := P) i) j = r * (P.cartan k j i : k) := by
  obtain ⟨r,e⟩ := scalar k ((P.isCover i).indecomposable k) (residue T i q)
  refine ⟨r,fun j => ?_⟩
  change test T j _ _ = _
  rw [test_probe]
  exact (e (sourceTrace k (𝟙 (P.obj j)))).trans
    (congrArg (r * ·) (trace_id (X := P.obj i) (Y := P.obj j) k))

theorem test_of_measure (b : W ⟶ W) :
    ∃ r : k, ∀ (i : J) (q : U ⟶ probe k (P.obj i) (P.obj i)),
      test T j b (q ≫ evaluate (P := P) i) = r * measure T (q ≫ evaluate (P := P) i) j := by
  obtain ⟨r,e⟩ := scalar k ((P.isCover j).indecomposable k) b
  refine ⟨r,fun i q => ?_⟩
  change _ = r * test T j (𝟙 _) _
  rw [test_probe,test_probe]
  exact e (targetTrace k (residue T i q))

end CatLib.ProjectiveTrace
