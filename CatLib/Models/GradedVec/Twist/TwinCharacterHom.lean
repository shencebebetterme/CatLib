/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:05:26 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinCharacterTrace
public import CatLib.FusionCategory.Center.Linear
public import CatLib.GroupTheory.EtaleTransfer

/-! # Character pairing in the twisted Drinfeld center

The conjugation action on graded maps is honest because the two projective
multipliers cancel. Averaging projects onto the maps respecting the
half-braidings. Its trace computes the dimension of the actual central Hom.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory GradedVec
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
    {h : IsAssociatorCocycle ω} (X Y : Center (TwistedGradedVec ω h))

/-- The inverse-transport character `tr(r_b⁻¹|X_a)`, extended by zero off `ab = ba`. -/
def inverseFluxCharacter (a b : G) : k :=
  if p : a*b=b*a then LinearMap.trace k _ (centralTransport X b p).symm.toLinearMap else 0

namespace GradedHom

/-- The space of degree-preserving families `∏ a, Hom(X_a,Y_a)`. -/
abbrev Maps := (a : G) → X.1.obj.obj ⟨a⟩ →ₗ[k] Y.1.obj.obj ⟨a⟩

/-- The diagonal action `(x ⋅ f)_a = rˢʸᵐᵐ_{Y,x} ∘ f_{x⁻¹ax} ∘ r_{X,x}`. -/
def act (x : G) : Module.End k (Maps X Y) where
  toFun f a := (centralTransport Y x (ConjugationAction.target_eq a x)).symm.toLinearMap ∘ₗ
    f (rightConjugation x a) ∘ₗ (centralTransport X x (ConjugationAction.target_eq a x)).toLinearMap
  map_add' f g := by
    funext a
    apply LinearMap.ext
    intro v
    simp
  map_smul' c f := by
    funext a
    apply LinearMap.ext
    intro v
    exact map_smul (centralTransport Y x (ConjugationAction.target_eq a x)).symm c _

theorem act_apply (f : Maps X Y) {a b : G} (x : G) (p : a*x=x*b)
    (v : X.1.obj.obj ⟨a⟩) :
    centralTransport Y x p (act X Y x f a v) = f b (centralTransport X x p v) := by
  have e := rightConjugation_target p
  subst b
  exact (centralTransport Y x _).apply_symm_apply _

/-- The factors `θ_a(x,y)` in the source and target cancel. -/
theorem act_mul (x y : G) (f : Maps X Y) :
    act X Y x (act X Y y f) = act X Y (x*y) f := by
  funext a
  apply LinearMap.ext
  intro v
  let p := ConjugationAction.target_eq a x
  let q := ConjugationAction.target_eq (rightConjugation x a) y
  have t : a*(x*y) = (x*y)*rightConjugation y (rightConjugation x a) := by
    rw [← rightConjugation_mul_apply]
    exact ConjugationAction.target_eq _ _
  apply (centralTransport Y x p).injective
  apply (centralTransport Y y q).injective
  rw [act_apply, act_apply, centralTransport_comp X x y p q v t, map_smul,
      centralTransport_comp Y x y p q _ t, act_apply]

/-- Forget the centrality condition on `f : X ⟶ Y`, keeping its graded components. -/
def components : (X ⟶ Y) →ₗ[k] Maps X Y where
  toFun f a := (f.f.hom.app ⟨a⟩).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem components_injective : Function.Injective (components X Y) := by
  intro f g e
  apply Center.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  apply NatTrans.ext
  funext ⟨a⟩
  apply ConcreteCategory.hom_ext
  intro v
  exact LinearMap.congr_fun (congrFun e a) v

/-- A graded map belongs to the center exactly when `x ⋅ f = f` for every `x ∈ G`. -/
theorem mem_range_iff (f : Maps X Y) :
    f ∈ LinearMap.range (components X Y) ↔ ∀ x, act X Y x f = f := by
  constructor
  · rintro ⟨g,rfl⟩ x
    funext a
    apply LinearMap.ext
    intro v
    let p := ConjugationAction.target_eq a x
    apply (centralTransport Y x p).injective
    rw [act_apply]
    exact map_centralTransport g x p v
  · intro hf
    refine ⟨homOfTransport (ObjectProperty.homMk (Discrete.natTrans fun ⟨a⟩ =>
      ModuleCat.ofHom (f a))) ?_, rfl⟩
    intro a b x p v
    have e := act_apply X Y f x p v
    rw [hf] at e
    exact e.symm

variable [Fintype G]

/-- The Reynolds operator `|G|⁻¹ ∑ x, (x ⋅ −)` on graded maps. -/
def average : Module.End k (Maps X Y) := (Fintype.card G : k)⁻¹ • ∑ x, act X Y x

theorem average_isProj (hc : (Fintype.card G : k) ≠ 0) :
    LinearMap.IsProj (LinearMap.range (components X Y)) (average X Y) := by
  constructor
  · intro f
    rw [mem_range_iff]
    intro x
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, act_mul]
    exact congrArg (fun v : Maps X Y => (Fintype.card G : k)⁻¹ • v)
      (Equiv.sum_comp (Equiv.mulLeft x) (fun y => act X Y y f))
  · intro f hf
    rw [mem_range_iff] at hf
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, hf, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hc]

/-- Fixed degrees of `x` contribute `χ_X(a,x) χ_Y⁻(a,x)` to the trace. -/
theorem trace_act (x : G) :
    LinearMap.trace k _ (act X Y x) =
      ∑ a, fluxCharacter X a x * inverseFluxCharacter Y a x := by
  let V (a : G) := X.1.obj.obj ⟨a⟩ →ₗ[k] Y.1.obj.obj ⟨a⟩
  let (a : G) : Module.Finite k (X.1.obj.obj ⟨a⟩) := X.1.property.2 a
  let (a : G) : Module.Finite k (Y.1.obj.obj ⟨a⟩) := Y.1.property.2 a
  rw [trace_pi_blocks V]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold fluxCharacter inverseFluxCharacter
  split
  · rename_i p
    refine trace_hom_composition _ _ _ ?_
    intro f v
    apply (centralTransport Y x p).injective
    change centralTransport Y x p (act X Y x (Pi.single a f) a v) =
      centralTransport Y x p ((centralTransport Y x p).symm (f (centralTransport X x p v)))
    rw [act_apply, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
  · rename_i p
    have ne : rightConjugation x a ≠ a := fun e =>
      p ((ConjugationAction.target_eq a x).trans (congrArg (x * ·) e))
    have zero : (LinearMap.proj a) ∘ₗ (act X Y x ∘ₗ LinearMap.single k V a) = 0 := by
      apply LinearMap.ext
      intro f
      apply LinearMap.ext
      intro v
      change act X Y x (Pi.single a f) a v = 0
      apply (centralTransport Y x (ConjugationAction.target_eq a x)).injective
      rw [act_apply, Pi.single_eq_of_ne ne, map_zero]
      rfl
    rw [zero, map_zero, zero_mul]

end GradedHom

open GradedHom in
/-- The character pairing on commuting pairs computes the categorical Hom dimension
when `|G|` is invertible in `k`. The formula uses inverse transport and works
without any unitarity hypothesis. -/
theorem hom_finrank_eq_character_sum [Fintype G] (hc : (Fintype.card G : k) ≠ 0) :
    (Module.finrank k (X ⟶ Y) : k) =
      (∑ a, ∑ x, fluxCharacter X a x * inverseFluxCharacter Y a x) / Fintype.card G := by
  let (a : G) : Module.Finite k (X.1.obj.obj ⟨a⟩) := X.1.property.2 a
  let (a : G) : Module.Finite k (Y.1.obj.obj ⟨a⟩) := Y.1.property.2 a
  rw [(LinearEquiv.ofInjective _ (components_injective X Y)).finrank_eq,
    ← (average_isProj X Y hc).trace, average, map_smul, map_sum, smul_eq_mul]
  simp_rw [trace_act]
  rw [Finset.sum_comm, div_eq_inv_mul]

end CatLib.TwistedGradedVec
