/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:13:41 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.MixedSimpleCoefficients
public import CatLib.TensorCategory.IntegralComparison

/-! # Uniqueness of simple-line functors on length categories (EGNO 1.9.15)

The mixed colimit represents the natural transformations needed in the
uniqueness argument. A functional nonzero at every chosen simple coefficient
induces an isomorphism on simples, hence on every finite-length object.
Neither projective covers nor a bound on the number of simples are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Module
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k]

private lemma exists_normalized_functional {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} {v : ι → V} (h : LinearIndependent k v) :
    ∃ f : Dual k V, ∀ i, f (v i) = 1 := by
  let l := (Finsupp.linearCombination k (fun _ : ι => (1 : k))).comp h.repr
  obtain ⟨f,hf⟩ := l.exists_extend
  refine ⟨f, fun i => ?_⟩
  let x : Submodule.span k (Set.range v) := ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have e : f (v i) = l x := DFunLike.congr_fun hf x
  rw [e, show l x = Finsupp.linearCombination k (fun _ : ι => (1 : k)) (h.repr x) from rfl,
    h.repr_eq_single i x rfl]
  simp

private lemma isIso_line {V W : ModuleCat.{u} k} [FiniteDimensional k V] [FiniteDimensional k W]
    (f : V ⟶ W) (dV : finrank k V = 1) (dW : finrank k W = 1) (x : V)
    (hx : f.hom x ≠ 0) : IsIso f := by
  have surj : Function.Surjective f.hom := by
    intro w
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' _ hx).mp dW w
    exact ⟨a • x, by rw [map_smul, ha]⟩
  apply (ConcreteCategory.isIso_iff_bijective f).mpr
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (dV.trans dW.symm)).mpr surj, surj⟩

variable {C : Type*} [Category* C] [Abelian C] [Linear k C] [EssentiallySmall.{u} C]
    (F G : C ⥤ ModuleCat.{u} k) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [∀ X, FiniteDimensional k (F.obj X)] [∀ X, FiniteDimensional k (G.obj X)]

/-- Two exact linear functors to finite-dimensional vector spaces which send
simples to lines are isomorphic on any essentially small length category. -/
theorem simpleLine_unique (finite : ∀ X : C, HasFiniteLength X)
    (hF : ∀ X : C, [Simple X] → finrank k (F.obj X) = 1)
    (hG : ∀ X : C, [Simple X] → finrank k (G.obj X) = 1) :
    Nonempty (F ≅ G) := by
  let := hasMixedColimit F G
  have exists_x (i : SimpleClass C) : ∃ x : F.obj i.rep, x ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp (by rw [hF]; exact Nat.zero_lt_one)
  have exists_φ (i : SimpleClass C) : ∃ φ : Dual k (G.obj i.rep), φ ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
      (by rw [Subspace.dual_finrank_eq, hG]; exact Nat.zero_lt_one)
  choose x hx using exists_x
  choose φ hφ using exists_φ
  obtain ⟨l, hl⟩ := exists_normalized_functional (simpleCoefficients_independent F G x φ hx hφ)
  let τ := mixedTransformation F G l
  have hs (i : SimpleClass C) : IsIso (τ.app i.rep) := by
    apply isIso_line _ (hF _) (hG _) (x i)
    intro h
    have e : φ i ((τ.app i.rep).hom (x i)) = 1 :=
      (mixedComponent_apply F G l _ _ _).trans (hl i)
    rw [h, map_zero] at e
    exact zero_ne_one e
  have (X : C) : IsIso (τ.app X) :=
    isIso_app_of_simple τ (fun _ h => h.map_of_exact F) (fun _ h => h.map_of_exact G) hs (finite X)
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

end CatLib.MatrixCoefficient
