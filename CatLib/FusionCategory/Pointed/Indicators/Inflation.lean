/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:50:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Indicators.ChangeCocycle
public import CatLib.FusionCategory.Pointed.Indicators.SubgroupConjugation
public import CatLib.GroupTheory.IndicatorCyclic

/-! # Indicators under inflation from a quotient killing H -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator.Inflation
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec GroupTheoreticalCategory SubgroupMaps
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable {G L : Type} [Group G] [Group L] {ω : G → G → G → ℂˣ}
  {v : L → L → L → ℂˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  (P : SubgroupDatum h) (p : G →* L) (l : IsAssociatorCocycle v)
  (u : IsNormalizedAssociator v) (ker : P.H ≤ p.ker)

def pull (p : G →* L) (v : L → L → L → ℂˣ) (a b c : G) := v (p a) (p b) (p c)

include h l in
theorem cocycle : IsAssociatorCocycle (ω * pull p v) := by
  intro a b c d
  simp only [Pi.mul_apply, pull, map_mul]
  rw [mul_mul_mul_comm, h a b c d, l (p a) (p b) (p c) (p d)]
  ac_rfl

include n u in
theorem normalized : IsNormalizedAssociator (ω * pull p v) := by
  constructor <;> intros <;> simp [pull, n.left, n.middle, n.right, u.left, u.middle, u.right]

include u ker in
theorem agree : Agree P.H ω (ω * pull p v) := by
  intro a b c m
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, pull]
  rcases m with t|t|t
  · rw [show p a = 1 from ker t, u.left, mul_one]
  · rw [show p b = 1 from ker t, u.middle, mul_one]
  · rw [show p c = 1 from ker t, u.right, mul_one]

theorem factor_pull (v : L → L → L → ℂˣ) (a : G) (m : ℤ) :
    factor (pull p v) a m = factor v (p a) m := by
  refine recurrence (by simp) ?_ m
  intro i
  simp [factor_succ, pull]

variable [Fintype G]
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "w" => cocycle h p l
local notation "d" => agree h P p u ker
local notation "Q" => Agree.datum P (w) (d)
local notation "E" => Agree.equivalence P (w) (d)

theorem degree {ν : G → G → G → ℂˣ} (f : IsAssociatorCocycle ν) (e : Agree P.H ω ν)
    (M : D) (a : G) (z : HasDegree M a) :
    HasDegree (hω := f) (hψ := (Agree.datum P f e).law)
      ((Agree.equivalence P f e).functor.obj M) a := by
  have eq : ((Agree.equivalence P f e).functor.obj M).X = (show TwistedGradedVec ν f from M.X) := by
    cases M; rfl
  unfold HasDegree
  rw [eq]
  exact z

/-- Trace determined by the two ungraded actions on the relevant fibers. -/
private noncomputable def raw {X Y : ModuleCat ℂ} (l r : X → Y) : ℂ :=
  if e : ∃ f : X ≃ₗ[ℂ] X, ∀ z : X, l (f z) = r z then
    LinearMap.trace ℂ _ e.choose.symm.toLinearMap else 0

private theorem raw_eq {X Y : ModuleCat ℂ} (l r : X → Y) (i : Function.Injective l)
    (f : X ≃ₗ[ℂ] X) (p : ∀ z, l (f z) = r z) :
    raw (X := X) (Y := Y) l r = LinearMap.trace ℂ _ f.symm.toLinearMap := by
  have e : ∃ f : X ≃ₗ[ℂ] X, ∀ z : X, l (f z) = r z := ⟨f,p⟩
  have t : e.choose = f := LinearEquiv.ext fun z => i ((e.choose_spec z).trans (p z).symm)
  rw [raw, dite_eq_left e, t]

open TwistedGradedVec.SubgroupDatum GradedVec.SubgroupAlgebra in
private theorem inv_mk (X : TwistedGradedVec ω h) (L : P.alg.X ⊗ X ⟶ X)
    (R : X ⊗ P.alg.X ⟶ X) (a : G) (x : P.H) (r : a*x.val = x.val*a)
    (uL mL uR mR mid) :
    inverseCharacter (P := P) ⟨X,L,uL,mL,R,uR,mR,mid⟩ a x =
      raw (X := X.obj.obj ⟨a⟩) (Y := X.obj.obj ⟨a*x.val⟩)
        (fun z => L.hom.app _ (pureTensor (supportedLines ℂ (P.H : Set G) (Set.toFinite _)).obj
          X.obj r.symm (basisVector P.H (Set.toFinite _) x) z))
        (fun z => R.hom.app _ (pureTensor X.obj (supportedLines ℂ (P.H : Set G) (Set.toFinite _)).obj
          (rfl : a*x.val = _) z (basisVector P.H (Set.toFinite _) x))) := by
  let M : Bimod P.alg P.alg := ⟨X,L,uL,mL,R,uR,mR,mid⟩
  rw [inverseCharacter, dite_eq_left r]
  exact (raw_eq _ _ (left_injective M x r.symm) (transport M x r) (left_transport M x r)).symm

theorem character {ν : G → G → G → ℂˣ} (f : IsAssociatorCocycle ν) (e : Agree P.H ω ν)
    (M : D) (a : G) (x : P.H) :
    inverseCharacter (P := Agree.datum P f e) (Agree.change P f e M) a x =
      inverseCharacter (P := P) M a x := by
  cases M with
  | mk X aL uL mL aR uR mR mid =>
    let Y : Bimod (Agree.datum P f e).alg (Agree.datum P f e).alg :=
      Agree.change P f e ⟨X,aL,uL,mL,aR,uR,mR,mid⟩
    have eq : Y = ⟨X,aL,Y.one_actLeft,Y.left_assoc,aR,Y.actRight_one,Y.right_assoc,Y.middle_assoc⟩ := rfl
    by_cases r : a*x.val = x.val*a
    · refine (congrArg (fun Z => inverseCharacter (P := Agree.datum P f e) Z a x) eq).trans ?_
      refine (inv_mk f (Agree.datum P f e) X aL aR a x r _ _ _ _ _).trans ?_
      exact (inv_mk h P X aL aR a x r uL mL uR mR mid).symm
    · simp only [inverseCharacter, dite_eq_right r]

theorem term_pull (M : D) (g : G) (x : P.H) (m : ℤ) :
    term (w) (Q) ((E).functor.obj M) m (g*x.val) =
      (↑(factor v (p g) (-m)) : ℂ)⁻¹ * term h P M m (g*x.val) := by
  unfold term
  by_cases t : (g*x.val)^(-m) ∈ P.H
  · rw [dite_eq_left t, dite_eq_left (show (g*x.val)^(-m) ∈ (Q).H from t), factor_mul, factor_pull, map_mul p g x.val,
      show p x.val = 1 from ker x.property, mul_one, Units.val_mul, mul_inv_rev, mul_assoc]
    exact congrArg (fun z : ℂ => (↑(factor v (p g) (-m)) : ℂ)⁻¹ *
      ((↑(factor ω (g*x.val) (-m)) : ℂ)⁻¹ * z)) (character h P (w) (d) M _ ⟨_,t⟩)
  · rw [dite_eq_right t, dite_eq_right (show (g*x.val)^(-m) ∉ (Q).H from t), mul_zero]

include ker in
/-- If the order of the image does not divide m then every term vanishes. -/
theorem term_zero (M : D) (g : G) (x : P.H) (m : ℕ) (hm : ¬ orderOf (p g) ∣ m) :
    term h P M m (g*x.val) = 0 := by
  apply dite_eq_right
  intro b
  apply hm
  have eq : p ((g*x.val)^(-(m : ℤ))) = 1 := ker b
  rw [map_zpow, map_mul, show p x.val = 1 from ker x.property, mul_one, zpow_neg,
    zpow_natCast, inv_eq_one] at eq
  exact orderOf_dvd_iff_pow_eq_one.mpr eq

abbrev value (q : PivotalStructure (D)) (M : D) (i : ℕ) : ℂ :=
  LinearMap.trace ℂ _ (cyclicRotationLinear ℂ q (Mᘁ : D) i)

local notation "D'" => GroupTheoreticalCategory (w) P.H P.ψ (SubgroupDatum.law (Q))

include n in
/-- A single pair of spherical structures compares all degrees and all simple
objects. This holds for arbitrary quotient groups and normalized cocycles. -/
theorem comparison :
    ∃ (q : PivotalStructure (D)) (r : PivotalStructure (D')), q.IsSpherical ∧ r.IsSpherical ∧
    ∀ (M : D) [Simple M] (g : G), HasDegree M g → ∀ i : ℕ,
      value h P q M i = (∑ x : P.H, term h P M (↑(i+1 : ℕ)) (g*x.val)) /
        Fintype.card (stabilizerAt P.H g) ∧
      value (w) (Q) r ((E).functor.obj M) i =
        (↑(factor v (p g) (-↑(i+1 : ℕ))) : ℂ)⁻¹ * value h P q M i ∧
      (¬ orderOf (p g) ∣ i+1 → value h P q M i = 0) := by
  obtain ⟨q,hq,b⟩ := simple_indicator h n P
  obtain ⟨r,hr,a⟩ := simple_indicator (w) (normalized n p u) (Q)
  refine ⟨q,r,hq,hr,fun M _ g hg i => ?_⟩
  have sm' (J : (D) ≌ (D')) : Simple (J.functor.obj M) := simple_obj J.functor M
  have sm := sm' (E)
  have hm := degree h P (w) (d) M g hg
  unfold value
  rw [b M g hg i, a _ g hm i]
  refine ⟨rfl, ?_, ?_⟩
  · rw [← mul_div_assoc, Finset.mul_sum]
    exact congrArg (· / (Fintype.card (stabilizerAt P.H g) : ℂ))
      (Finset.sum_congr rfl fun x _ => term_pull h P p l u ker M g x _)
  · intro m
    rw [Finset.sum_eq_zero (fun x _ => term_zero h P p ker M g x _ m), zero_div]

end CatLib.GroupIndicator.Inflation
