/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:06:58 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.GradedNoetherian

/-! # Several periodic extensions of the tensor unit

Each period acts on the source by tensoring and splicing, or equivalently
on the target by the graded central action. The ascending chain condition
therefore passes from the two tensor products with the middle objects
to the given source.
-/

@[expose] public section
noncomputable section
namespace CatLib.YonedaAlgebra
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory GradedChain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {k : Type*} [Field k] [Linear k C] [Linear k D]

namespace TwoStep
variable {X : C} (s : TwoStep X) (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Y : D} (e : F.obj X ≅ Y)

/-- Apply an exact functor and identify the endpoints along an isomorphism. -/
def map : TwoStep Y where
  K := F.obj s.K
  P := F.obj s.P
  Q := F.obj s.Q
  i := F.map s.i
  p := F.map s.p ≫ e.hom
  j := e.inv ≫ F.map s.j
  q := F.map s.q
  w := by rw [← Category.assoc, ← F.map_comp, s.w, F.map_zero, zero_comp]
  v := by rw [Category.assoc, ← F.map_comp, s.v, F.map_zero, comp_zero]
  first := by
    refine ShortComplex.shortExact_of_iso ?_ (s.first.map_of_exact F)
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
  second := by
    refine ShortComplex.shortExact_of_iso ?_ (s.second.map_of_exact F)
    exact ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) (by simp) (by simp)

variable (k) [HasExt C] [HasExt D] [F.Linear k]

theorem map_period :
    (s.map F e).period = mapComponent k F e 2 s.period := by
  have a : (s.map F e).first.extClass =
      (Ext.mk₀ e.inv).comp (s.first.map_of_exact F).extClass (zero_add 1) := by
    have h := (s.map F e).first.extClass_naturality (s.first.map_of_exact F)
      (ShortComplex.Hom.mk (𝟙 _) (𝟙 _) e.inv (by simp [map]) (by simp [map]))
    exact (Ext.comp_mk₀_id _).symm.trans h
  have b : (s.map F e).second.extClass =
      (s.second.map_of_exact F).extClass.comp (Ext.mk₀ e.hom) (add_zero 1) := by
    have h := (s.second.map_of_exact F).extClass_naturality (s.map F e).second
      (ShortComplex.Hom.mk e.hom (𝟙 _) (𝟙 _) (by simp [map]) (by simp [map]))
    exact (Ext.mk₀_id_comp _).symm.trans h.symm
  rw [period, a, b, mapComponent_apply, period, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc _ _ _ (zero_add 1) rfl (show 0+1+1=2 by rfl),
    Ext.comp_assoc _ _ _ rfl (add_zero 1) (show 1+1+0=2 by rfl)]

end TwoStep

variable (k) [HasExt C] [EnoughProjectives C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteLimits (tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)]
    {ι : Type*} (s : ι → TwoStep (𝟙_ C)) (M : C)

/-- The family of degree-two classes acting at the target. -/
def periods (i : ι) : Ext M M 2 := mapComponent k (tensorRight M) (λ_ M) 2 (s i).period

theorem acc_tensor (i : ι) (X : C)
    (hp : Acc (operators k (periods k s M) ((s i).P ⊗ X)))
    (hq : Acc (operators k (periods k s M) ((s i).Q ⊗ X))) :
    Acc (operators k (periods k s M) X) := by
  refine ((s i).map (tensorRight X) (λ_ X)).acc i ?_ hp hq
  intro n x
  rw [TwoStep.map_period k]
  have t (d : ℕ) (h : 2+n = d) (g : n+2 = d) :
      (periods k s X i).comp x h = x.comp (periods k s M i) g := by
    subst d
    simpa only [periods, pow_mul, neg_one_sq, one_pow, one_smul] using
      action_comp k (s i).period x
  exact t _ _ _


omit [EnoughProjectives C] [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)] in
/-- An ACC proof using the chosen tensor periods produces generators for
the actual cohomology action, without requiring an algebra structure on
the coefficient object. -/
theorem generators_of_periods (a : Acc (operators k (periods k s M) M)) :
    ∃ (n : ℕ) (g : Fin n → YonedaAlgebra M), ∀ x : YonedaAlgebra M,
      ∃ b : Fin n → YonedaAlgebra (𝟙_ C), x = ∑ i, action k M (b i) * g i := by
  obtain ⟨n,g,h⟩ := generators_of_acc a
  refine ⟨n,g,coefficients_of_generators (action k M) g fun U gen act =>
    h U gen fun i x hx => ?_⟩
  have z := act (of 2 (s i).period) x hx
  rw [action, mapTo_of] at z
  exact z

end CatLib.YonedaAlgebra
