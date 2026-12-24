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

private theorem unique_of_simple_test (finite : ∀ X : C, HasFiniteLength X)
    (hF : ∀ X : C, [Simple X] → 0 < finrank k (F.obj X))
    (hG : ∀ X : C, [Simple X] → 0 < finrank k (G.obj X))
    (test : ∀ (τ : F ⟶ G) (S : C) [Simple S] (x : F.obj S),
      (τ.app S).hom x ≠ 0 → IsIso (τ.app S)) :
    Nonempty (F ≅ G) := by
  let := hasMixedColimit F G
  have exists_x (i : SimpleClass C) : ∃ x : F.obj i.rep, x ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp (hF _)
  have exists_φ (i : SimpleClass C) : ∃ φ : Dual k (G.obj i.rep), φ ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
      (by rw [Subspace.dual_finrank_eq]; exact hG _)
  choose x hx using exists_x
  choose φ hφ using exists_φ
  obtain ⟨l, hl⟩ := exists_normalized_functional (simpleCoefficients_independent F G x φ hx hφ)
  let τ := mixedTransformation F G l
  have hs (i : SimpleClass C) : IsIso (τ.app i.rep) := by
    apply test τ i.rep (x i)
    intro h
    have e : φ i ((τ.app i.rep).hom (x i)) = 1 :=
      (mixedComponent_apply F G l _ _ _).trans (hl i)
    rw [h, map_zero] at e
    exact zero_ne_one e
  have (X : C) : IsIso (τ.app X) :=
    isIso_app_of_simple τ (fun _ h => h.map_of_exact F) (fun _ h => h.map_of_exact G) hs (finite X)
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

/-- Two exact linear functors to finite-dimensional vector spaces which send
simples to lines are isomorphic on any essentially small length category. -/
theorem simpleLine_unique (finite : ∀ X : C, HasFiniteLength X)
    (hF : ∀ X : C, [Simple X] → finrank k (F.obj X) = 1)
    (hG : ∀ X : C, [Simple X] → finrank k (G.obj X) = 1) :
    Nonempty (F ≅ G) := by
  refine unique_of_simple_test F G finite (fun S _ => by rw [hF]; exact Nat.zero_lt_one)
    (fun S _ => by rw [hG]; exact Nat.zero_lt_one) ?_
  exact fun τ S _ => isIso_line _ (hF S) (hG S)

section
omit [EssentiallySmall.{u} C] [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A nonzero component on a simple is invertible when both functors realize
the simple in dimension equal to its division algebra. A nonzero vector then
generates the target under the action of all endomorphisms. -/
theorem isIso_app_of_end_dimension (τ : F ⟶ G) (S : C) [Simple S]
    (hF : finrank k (F.obj S) = finrank k (S ⟶ S))
    (hG : finrank k (G.obj S) = finrank k (S ⟶ S))
    (x : F.obj S) (hx : (τ.app S).hom x ≠ 0) : IsIso (τ.app S) := by
  let y := (τ.app S).hom x
  let L : (S ⟶ S) →ₗ[k] G.obj S := {
    toFun g := (G.map g).hom y
    map_add' g h := by rw [G.map_add]; rfl
    map_smul' r g := by rw [G.map_smul]; rfl }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro g hg
    by_contra ne
    have := isIso_of_hom_simple ne
    exact hx ((ConcreteCategory.bijective_of_isIso (G.map g)).1
      (show (G.map g).hom y = (G.map g).hom 0 by rw [map_zero]; exact hg))
  have : FiniteDimensional k (S ⟶ S) :=
    Module.finite_of_finrank_pos (by rw [← hG]; exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,hx⟩)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hG.symm).mp inj
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  suffices h : Function.Surjective (τ.app S).hom from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hF.trans hG.symm)).mpr h,h⟩
  intro z
  obtain ⟨g,rfl⟩ := surj z
  exact ⟨(F.map g).hom x, congrArg (fun f : F.obj S ⟶ G.obj S => f.hom x) (τ.naturality g)⟩

end

/-- In a locally finite category the exact linear functor sending each simple
to a space of the dimension of its endomorphism algebra is unique up to iso. -/
theorem simpleEnd_unique [LocallyFinite k C]
    (hF : ∀ X : C, [Simple X] → finrank k (F.obj X) = finrank k (X ⟶ X))
    (hG : ∀ X : C, [Simple X] → finrank k (G.obj X) = finrank k (X ⟶ X)) :
    Nonempty (F ≅ G) := by
  have pos (S : C) [Simple S] : 0 < finrank k (S ⟶ S) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,id_nonzero S⟩
  refine unique_of_simple_test F G (LocallyFinite.finite_length (k := k))
    (fun S _ => by rw [hF]; exact pos S) (fun S _ => by rw [hG]; exact pos S) ?_
  exact fun τ S _ => isIso_app_of_end_dimension F G τ S (hF S) (hG S)

end CatLib.MatrixCoefficient
