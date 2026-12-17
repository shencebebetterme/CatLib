/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:29:33 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.AlgebraicFrame
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Spanning and separation by algebraic matrices -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- A predicate whose solutions span the ambient vector space. -/
def Spanning (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (p : V → Prop) : Prop :=
  ∀ U : Submodule k V, (∀ z, p z → z ∈ U) → ∀ z, z ∈ U

namespace Spanning
variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {p : V → Prop} {q : W → Prop}

theorem of_equiv (e : V ≃ₗ[k] W) (h : Spanning k q) (hp : ∀ v, q (e v) → p v) :
    Spanning k p := by
  intro U hu v
  have hm := h (U.comap e.symm.toLinearMap) (fun w hw => hu _ (hp _ (by simpa))) (e v)
  simpa using hm

theorem pi {I : Type*} [Finite I] {D : I → Type*} [∀ i, AddCommGroup (D i)]
    [∀ i, Module k (D i)] (r : ∀ i, D i → Prop) (hz : ∀ i, r i 0)
    (hs : ∀ i, Spanning k (r i)) : Spanning k (fun f : ∀ i, D i => ∀ i, r i (f i)) := by
  let := Fintype.ofFinite I
  intro U hu f
  have e : ∑ i, LinearMap.single k D i (f i) = f := by
    ext i
    simp [Finset.sum_apply]
  rw [← e]
  apply U.sum_mem
  intro i _
  apply hs i (U.comap (LinearMap.single k D i)) _ (f i)
  intro v hv
  apply hu
  intro j
  by_cases h : i = j
  · subst j
    simpa using hv
  · simpa [Pi.single_eq_of_ne (Ne.symm h)] using hz j

theorem span (h : Spanning k p) : ⊤ ≤ Submodule.span k {v | p v} :=
  fun v _ => h _ (fun _ a => Submodule.subset_span a) v

end Spanning

namespace AlgebraicFrame
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]
    {X Y : C} (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y)

private theorem scalar_factor {i j : SimpleClass C} (f : i.rep ⟶ j.rep) :
    ∃ a : k, ∃ v : i.rep ⟶ j.rep, AlgScalar k v ∧ f = a • v := by
  by_cases h : f = 0
  · exact ⟨1,0,AlgScalar.zero i j, by simp [h]⟩
  let := isIso_of_hom_simple h
  have e : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
  subst j
  obtain ⟨a,ha⟩ := (split_of_isAlgClosed C k i.rep).2 (End.of f)
  exact ⟨a,_,AlgScalar.id i, by simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom ha.symm⟩

/-- The matrix units span the whole Hom space. -/
theorem spanning : Spanning k (A.Defined B) := by
  intro U h f
  rw [← A.expand B f]
  refine U.sum_mem fun i _ => U.sum_mem fun j _ => ?_
  obtain ⟨a,v,hv,e⟩ := scalar_factor (k := k) (A.ι i ≫ f ≫ B.π j)
  rw [e, Linear.smul_comp, Linear.comp_smul]
  apply U.smul_mem
  apply h
  intro m n
  simpa only [Category.assoc] using ((A.pairing m i).comp hv).comp (B.pairing j n)

private theorem simple_probe {i j : SimpleClass C} (f : i.rep ⟶ j.rep) (h : f ≠ 0) :
    ∃ l : (i.rep ⟶ j.rep) →ₗ[k] k, l f ≠ 0 ∧
      ∀ g, AlgScalar k g → l g ∈ algebraicClosure ℚ k := by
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

/-- Matrix entries separate arbitrary morphisms and take algebraic values on
algebraic morphisms. This is the dual counterpart to `spanning`. -/
theorem separate (f : X ⟶ Y)
    (h : ∀ l : (X ⟶ Y) →ₗ[k] k, (∀ g, A.Defined B g → l g ∈ algebraicClosure ℚ k) → l f = 0) :
    f = 0 := by
  rw [← A.expand B f]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have e : A.ι i ≫ f ≫ B.π j = 0 := by
    by_contra hn
    obtain ⟨l,h1,h2⟩ := simple_probe (k := k) _ hn
    exact h1 (h (l.comp ((Linear.leftComp k _ (A.ι i)).comp (Linear.rightComp k _ (B.π j))))
      (fun g hg => h2 _ (hg i j)))
  simp [e]

end AlgebraicFrame
end CatLib.Semisimple
