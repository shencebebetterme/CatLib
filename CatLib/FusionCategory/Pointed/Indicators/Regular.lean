/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:48:13 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinCharacterHom
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix
public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # The regular character of the twisted double -/

@[expose] public section
noncomputable section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory Limits GradedVec TwistedGradedVec FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (T)
local notation "L" => SimpleClass (Z)
set_option quotPrecheck false in
local notation "d" => fun i : L => ribbonTrace ℂ (centerRibbon h) i.rep (𝟙 _)
local notation "t" => twistScalar ℂ (centerRibbon h)
local notation "θ" => doubleTheta ω

def shift (a x : G) : (G → ℂ) ≃ₗ[ℂ] (G → ℂ) where
  toFun f y := (θ a x y : ℂ) * f (x*y)
  invFun f y := (θ a x (x⁻¹*y) : ℂ)⁻¹ * f (x⁻¹*y)
  left_inv f := by
    funext y
    simp
  right_inv f := by
    funext y
    simp
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' c f := funext fun _ => mul_left_comm _ c _

def diagram (G : Type) := Discrete.functor (fun _ : G => ModuleCat.of ℂ (G → ℂ))

def action (h : IsAssociatorCocycle ω) : ConjugationAction ω (diagram G) where
  transport {a b} x _ := shift (ω := ω) a x
  comp {a b c} x y p q v := by
    funext z
    change (θ b y z : ℂ) * ((θ a x (y*z) : ℂ) * v (x*(y*z))) =
      (θ a x y : ℂ) * ((θ a (x*y) z : ℂ) * v (x*y*z))
    rw [← mul_assoc, ← mul_assoc (θ a x y : ℂ), ← Units.val_mul, ← Units.val_mul,
      doubleTheta_cocycle h, rightConjugation_target p,mul_assoc x]

def regular : Z :=
  let V : T := ⟨diagram G, Set.toFinite _, fun _ =>
    inferInstanceAs (Module.Finite ℂ (G → ℂ))⟩
  ConjugationAction.centerObject (X := V) h (action h)

include n in
theorem flux_regular (a x : G) :
    fluxCharacter (regular h) a x = if x = 1 then (Fintype.card G : ℂ) else 0 := by
  unfold fluxCharacter
  split
  · rename_i p
    have e : (centralTransport (regular h) x p).toLinearMap = (shift (ω := ω) a x).toLinearMap :=
      LinearMap.ext fun v => centralTransport_centerObject (X := (regular h).1) (action h) x p v
    rw [e]
    change LinearMap.trace ℂ (G → ℂ) (shift (ω := ω) a x).toLinearMap = _
    rw [trace_pi_single]
    by_cases hx : x = 1
    · subst x
      simp [shift,doubleTheta,n.left,n.middle]
    rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun i _ => ?_
    have ne : x*i ≠ i := fun he => hx (mul_right_cancel (he.trans (one_mul i).symm))
    change (θ a x i : ℂ) * (Pi.single i 1 : G → ℂ) (x*i) = 0
    rw [Pi.single_eq_of_ne ne,mul_zero]
  · rename_i p
    rw [ite_eq_right (show x ≠ 1 from fun e => p (by simp [e]))]

include n in
theorem multiplicity (i : L) : (Module.finrank ℂ (i.rep ⟶ regular h) : ℂ) = (d) i := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [simple_hom_finrank_swap ℂ i.rep, hom_finrank_eq_character_sum _ _ hc]
  have one (a : G) : inverseFluxCharacter i.rep a 1 =
      (Module.finrank ℂ (i.rep.1.obj.obj ⟨a⟩) : ℂ) := by
    unfold inverseFluxCharacter
    rw [dite_eq_left (show a*1=1*a by simp)]
    have e : (centralTransport i.rep 1 (show a*1=1*a by simp)).symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      apply (centralTransport i.rep 1 (show a*1=1*a by simp)).injective
      exact ((centralTransport i.rep 1 _).apply_symm_apply v).trans
        ((conjugationAction i.rep).transport_one n a v).symm
    rw [e,LinearMap.trace_id]
  simp only [flux_regular h n, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, one, ← Finset.mul_sum, mul_div_cancel_left₀ _ hc]
  exact (centerDimension_eq_sum h i.rep).symm

variable [Fintype (SimpleClass (Center (TwistedGradedVec ω h)))]

theorem flux_decomposition (W : Z) (a x : G) :
    fluxCharacter W a x = ∑ i : L, (Module.finrank ℂ (i.rep ⟶ W) : ℂ) * fluxCharacter i.rep a x := by
  obtain ⟨l,B,⟨e⟩⟩ := exists_rep_decomposition ℂ W
  rw [← sum_simple_weights ℂ e (fun i => fluxCharacter i.rep a x)]
  simp only [SimpleClass.of_rep]
  unfold fluxCharacter
  by_cases p : a*x=x*a
  · simp only [dite_eq_left p]
    let inc (j : Fin l) := biproduct.ι (fun j => (B j).rep) j ≫ e.inv
    let pr (j : Fin l) := e.hom ≫ biproduct.π (fun j => (B j).rep) j
    have total : ∑ j, pr j ≫ inc j = 𝟙 W := by
      simp only [pr,inc,Category.assoc,← Preadditive.comp_sum]
      simp_rw [← Category.assoc (biproduct.π _ _)]
      rw [← Preadditive.sum_comp,biproduct.total]
      simp
    let tr (Y : Z) : (Y ⟶ Y) →ₗ[ℂ] ℂ :=
      { toFun := fun f => LinearMap.trace ℂ _ ((centralTransport Y x p).toLinearMap ∘ₗ
          (f.f.hom.app ⟨a⟩).hom)
        map_add' := fun f g => by
          change LinearMap.trace ℂ _ (_ ∘ₗ ((f.f.hom.app ⟨a⟩).hom + (g.f.hom.app ⟨a⟩).hom)) = _
          rw [LinearMap.comp_add,map_add]
        map_smul' := fun c f => by
          change LinearMap.trace ℂ _ (_ ∘ₗ (c • (f.f.hom.app ⟨a⟩).hom)) = _
          rw [LinearMap.comp_smul,map_smul]; rfl }
    change tr W (𝟙 W) = ∑ j, _
    rw [← total,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let u := ((inc j).f.hom.app ⟨a⟩).hom
    let v := ((pr j).f.hom.app ⟨a⟩).hom
    have hv : v ∘ₗ u = LinearMap.id := congrArg
      (fun f : (B j).rep ⟶ (B j).rep => (f.f.hom.app ⟨a⟩).hom)
      (show inc j ≫ pr j = 𝟙 _ by simp [inc,pr])
    have comm : (centralTransport W x p).toLinearMap ∘ₗ u =
        u ∘ₗ (centralTransport (B j).rep x p).toLinearMap :=
      LinearMap.ext fun w => (map_centralTransport (inc j) x p w).symm
    change LinearMap.trace ℂ _ ((centralTransport W x p).toLinearMap ∘ₗ (u ∘ₗ v)) = _
    rw [← LinearMap.comp_assoc, comm, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc,
      hv, LinearMap.id_comp]
  · simp [p]

include n in
theorem regular_sum (a x : G) :
    ∑ i : L, (d) i * fluxCharacter i.rep a x =
      if x = 1 then (Fintype.card G : ℂ) else 0 := by
  rw [← flux_regular h n a x, flux_decomposition]
  simp_rw [multiplicity h n]

end CatLib.GroupIndicator
