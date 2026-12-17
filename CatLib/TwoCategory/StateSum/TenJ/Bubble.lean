/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:58:59 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Caps
public import CatLib.TwoCategory.StateSum.TenJ.Duality
public import Mathlib.LinearAlgebra.Trace

/-! # Weighted resolution of the identity by trace-dual pairs

In a split semisimple category, a weighted family of objects resolves
the identity exactly when its Hom dimensions recover the simple traces.
This is the linear argument in Douglas–Reutter, Corollary B.7.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory TwoCategory.StateSum
open scoped Classical
variable {k C : Type*} [Field k] [Category* C] [Abelian C] [Linear k C]

variable (t : CyclicTrace k C k) {X Y : C}

/-- Contract the basis of `X ⟶ Y` against its trace dual, closing at `Y`. -/
def bubble [(t.contraction X Y).IsPerfPair] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (X ⟶ Y)) : Y ⟶ Y :=
  ∑ i, (t.contraction X Y).toPerfPair.symm (b.coord i) ≫ b i

/-- An insertion into the bubble computes the ordinary trace of
postcomposition on `X ⟶ Y`. -/
theorem trace_bubble [(t.contraction X Y).IsPerfPair] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k (X ⟶ Y)) (u : Y ⟶ Y) :
    t.tr Y (t.bubble b ≫ u) = LinearMap.trace k _ (Linear.rightComp k X u) := by
  rw [bubble, Preadditive.sum_comp, map_sum, LinearMap.trace_eq_matrix_trace k b,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Category.assoc, Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact LinearMap.congr_fun (LinearMap.apply_symm_toPerfPair_self
    (t.contraction X Y) (b.coord i)) (b i ≫ u)

variable [LocallyFinite k C] {I : Type*} [Fintype I] (P : I → C) (w : I → k)

/-- The weighted character of the representable functors `Hom(P i, −)`. -/
def representableTrace : CyclicTrace k C k where
  tr Y := ∑ i, w i • (LinearMap.trace k (P i ⟶ Y)).comp (Linear.comp (P i) Y Y).flip
  cyclic := by
    intro Y Z u v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (w i • ·) ?_
    have comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
        (Linear.comp (P i) A D (S := k)).flip (f ≫ g) =
        (Linear.rightComp k (P i) g).comp (Linear.rightComp k (P i) f) :=
      LinearMap.ext fun z => (Category.assoc z f g).symm
    rw [comp, comp, LinearMap.trace_comp_comm']

theorem representableTrace_id (Y : C) :
    (representableTrace P w).tr Y (𝟙 Y) =
      ∑ i, w i * (Module.finrank k (P i ⟶ Y) : k) := by
  simp only [representableTrace, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Linear.comp (P i) Y Y (S := k)).flip (𝟙 Y) = LinearMap.id :=
    LinearMap.ext fun z => Category.comp_id z
  rw [e, LinearMap.trace_id]

/-- Recover the identity of any semisimple object by averaging trace-dual
pairs. It suffices to check the scalar dimension formula on simple objects. -/
theorem sum_bubble [IsAlgClosed k] (hY : IsFiniteSemisimple Y)
    (nd : t.radical Y Y = ⊥) [∀ i, (t.contraction (P i) Y).IsPerfPair]
    (mass : ∀ (Z : C) [Simple Z],
      ∑ i, w i * (Module.finrank k (P i ⟶ Z) : k) = t.tr Z (𝟙 Z))
    {ι : I → Type*} [∀ i, Fintype (ι i)] (b : ∀ i, Module.Basis (ι i) k (P i ⟶ Y)) :
    ∑ i, w i • t.bubble (b i) = 𝟙 Y := by
  apply sub_eq_zero.mp
  rw [← Submodule.mem_bot (R := k), ← nd]
  intro u
  rw [Preadditive.sub_comp, Category.id_comp, map_sub, sub_eq_zero,
    Preadditive.sum_comp, map_sum]
  refine Eq.trans ?_ (trace_ext (representableTrace P w) t
    (fun Z _ => (representableTrace_id P w Z).trans (mass Z)) hY u)
  simp only [Linear.smul_comp, map_smul, trace_bubble, representableTrace,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rfl

end CatLib.CyclicTrace
