/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:53:11 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FramedCategory
public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-! # Base change of simple matrix spaces

The matrix entries separate morphisms and take their values in the smaller
field. Applied to evaluation against the dual space, the perfect pairing
criterion supplies simultaneous bases over both fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
set_option maxHeartbeats 750000
open CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] {K : IntermediateField ℚ k}

omit [CharZero k] in
private theorem baseChange_of_separating {K : Type*} [Field K] [Algebra K k] {V : Type*} [AddCommGroup V] [Module k V]
    [Module K V] [IsScalarTower K k V] [FiniteDimensional k V] (U : Submodule K V)
    (span : ⊤ ≤ Submodule.span k (U : Set V))
    (sep : ∀ x : V, (∀ l : V →ₗ[k] k, (∀ v ∈ U, l v ∈ (algebraMap K k).range) → l x = 0) → x = 0) :
    IsBaseChange k U.subtype := by
  let N : Submodule K (Module.Dual k V) := {
    carrier := {l | ∀ v ∈ U, l v ∈ (algebraMap K k).range}
    zero_mem' := fun _ _ => zero_mem _
    add_mem' := fun hf hg v h => add_mem (hf v h) (hg v h)
    smul_mem' := by
      intro a f hf v h
      change a • f v ∈ _
      rw [Algebra.smul_def]
      exact mul_mem (Set.mem_range_self _) (hf v h) }
  have sN : Submodule.span k (N : Set (Module.Dual k V)) = ⊤ := by
    let L := Submodule.span k (N : Set (Module.Dual k V))
    have hL : L.dualCoannihilator = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => sep x fun l hl => ?_
      exact (Submodule.mem_dualCoannihilator x).mp hx l (Submodule.subset_span hl)
    change L = ⊤
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := L), hL, Submodule.dualAnnihilator_bot]
  obtain ⟨n,b,d,hd⟩ := LinearMap.exists_basis_basis_of_span_eq_top_of_mem_algebraMap
    (Module.Dual.eval k V) U N (top_unique span) sN
    (fun x hx l hl => hl x hx)
  let e := (d.baseChange k).equiv b (Equiv.refl _)
  apply IsBaseChange.of_equiv e
  have eq : (e.toLinearMap.restrictScalars K).comp (TensorProduct.mk K k U 1) = U.subtype := by
    apply d.ext
    intro i
    change e (1 ⊗ₜ[K] d i) = (d i : V)
    rw [← Module.Basis.baseChange_apply]
    simp only [e, Module.Basis.equiv_apply, Equiv.refl_apply, hd]
  exact fun x => DFunLike.congr_fun eq x

namespace Framed
attribute [local instance] restrictLinear
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C] [IsAlgClosed k]

private theorem probe {i j : SimpleClass C} (f : i.rep ⟶ j.rep) (h : f ≠ 0) :
    ∃ l : (i.rep ⟶ j.rep) →ₗ[k] k, l f ≠ 0 ∧ ∀ g, ScalarOver K g → l g ∈ K := by
  let := isIso_of_hom_simple h
  have e : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  subst j
  let t : k ≃ₗ[k] (i.rep ⟶ i.rep) :=
    (AlgEquiv.ofBijective (Algebra.ofId k (End i.rep))
      (split_of_isAlgClosed C k i.rep)).toLinearEquiv ≪≫ₗ End.linearEquiv
  refine ⟨t.symm.toLinearMap, fun hz => h (t.symm.injective (hz.trans (map_zero t.symm).symm)), ?_⟩
  rintro _ (rfl | ⟨e,a,ha,rfl⟩)
  · rw [map_zero]
    exact zero_mem _
  · change t.symm (t a) ∈ _
    rwa [LinearEquiv.symm_apply_apply]

/-- Extension of scalars on the rational matrices recovers exactly the
original Hom space, without additional linear relations. -/
theorem isBaseChange (A B : Framed K C) :
    letI := IsScalarTower.restrictScalars K k (A.obj ⟶ B.obj)
    IsBaseChange k (matrices A B).subtype := by
  let := IsScalarTower.restrictScalars K k (A.obj ⟶ B.obj)
  have hs : ⊤ ≤ Submodule.span k (matrices A B : Set (A.obj ⟶ B.obj)) :=
    (AlgebraicFrame.spanning_over A.rational B.rational).span
  refine baseChange_of_separating (k := k) (K := ↥K) (V := A.obj ⟶ B.obj)
    (matrices A B) hs ?_
  intro f h
  rw [← A.frame.expand B.frame f]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have e : A.frame.ι i ≫ f ≫ B.frame.π j = 0 := by
    by_contra hn
    obtain ⟨l,h1,h2⟩ := probe (K := K) _ hn
    exact h1 (h (l.comp ((Linear.leftComp k _ (A.frame.ι i)).comp
      (Linear.rightComp k _ (B.frame.π j)))) (fun g hg => ⟨⟨_,h2 _ (hg i j)⟩,rfl⟩))
  simp [e]

end Framed
end CatLib.Semisimple
