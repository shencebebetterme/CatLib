/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:59:01 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerScalars
public import CatLib.FusionCategory.Pointed.StabilizerClassification
public import CatLib.FusionCategory.Pointed.NormalizerHom

/-! # Realizing all scalar trivializations at a normalizer representative -/

@[expose] public section
noncomputable section
namespace CatLib.GelakiNaidu
open CategoryTheory MonoidalCategory Limits GradedVec
open GroupTheoreticalCategory TwistedGradedVec TwistedGradedVec.SubgroupDatum
open Subgroup
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
    {hω : IsAssociatorCocycle ω} {P : SubgroupDatum hω}
local notation "T" => TwistedGradedVec ω hω
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "D" => Bimod P.alg P.alg
local notation "N" => normalizer (P.H : Set G)
local notation "Ω" => (fun a b c => (ω a b c)⁻¹)

open GroupIndicator
variable {M Q : Bimod P.alg P.alg} {x y : normalizer (P.H : Set G)}
    (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1)

variable {ρ : P.H → kˣ}
local notation "S" => stabilizerAt P.H x.val

omit [Finite G] in
theorem scalar_normalizer (a b : Sᵐᵒᵖ) :
    scalar P x.val a b = multiplier Ω P.ψ x b.unop.val a.unop.val := by
  have w (s : S) : back x.val s = (conj x s.val)⁻¹ := back_atNormalizer (x := x) s.val
  simp only [scalar,multiplier,w,inv_inv]

theorem ActsBy.trivializes (a : ActsBy M x ρ) (hx : HasDegree M x.val) :
    Trivializes Ω P.ψ x ρ := by
  let : Nontrivial (fiber M x.val) := hx
  obtain ⟨v,nv⟩ := exists_ne (0 : fiber M x.val)
  intro h t
  have e := action_mul M x.val (atNormalizer x h) (atNormalizer x t) v
  have z := (scalar_eq x.val (MulOpposite.op (atNormalizer x t))
    (MulOpposite.op (atNormalizer x h))).symm.trans (scalar_normalizer (x := x) _ _)
  change beta (P := P) x.val (atNormalizer x h) (atNormalizer x t) =
    multiplier Ω P.ψ x h t at z
  rw [z,a,a,show atNormalizer x h * atNormalizer x t = atNormalizer x (h*t) from rfl,
    a,smul_smul,smul_smul] at e
  apply (div_eq_iff_eq_mul).mpr
  exact Units.ext (smul_left_injective k nv e)

def scalarAction (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1)
    (e : Trivializes Ω P.ψ x ρ) : ProjectiveRightAction (scalar P x.val) k where
  act a := LinearEquiv.smulOfUnit (ρ a.unop.val)
  one v := by
    have t := e 1 1
    have j := (scalar_one x.val n u (1 : Sᵐᵒᵖ)).1
    rw [scalar_normalizer (x := x)] at j
    change multiplier Ω P.ψ x 1 1 = 1 at j
    rw [j,one_mul,mul_div_cancel_right] at t
    change (ρ 1 : k) • v = v
    rw [t,Units.val_one,one_smul]
  comp a b v := by
    change (ρ b.unop.val : k) • (ρ a.unop.val : k) • v =
      (scalar P x.val a b : k) • (ρ (b.unop.val*a.unop.val) : k) • v
    rw [smul_smul,smul_smul,scalar_normalizer (x := x)]
    exact congrArg (fun r : kˣ => (r : k) • v) ((div_eq_iff_eq_mul).mp (e _ _))

omit [Finite G] in
theorem scalarAction_irred (e : Trivializes Ω P.ψ x ρ)
    (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1) :
    (scalarAction n u e).Irreducible :=
  ⟨inferInstance,fun U _ => eq_bot_or_eq_top U⟩

variable [IsAlgClosed k] [CharZero k]

theorem invertible_of_line [Simple M] (d : Module.finrank k (fiber M x.val) = 1) :
    IsTensorInvertible M := by
  have hx : HasDegree M x.val := Module.nontrivial_of_finrank_pos (by rw [d];decide)
  apply invertible_of_finrank M x.val
  intro g
  split
  · rename_i hg
    let a : P.H := ⟨x.val⁻¹ * g,hg⟩
    exact (rightEquiv M a (mul_inv_cancel_left x.val g)).finrank_eq.symm.trans d
  · rename_i ng
    by_contra w
    have hg : HasDegree M g := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero w)
    obtain ⟨a,ha,b,hb,rfl⟩ := DoubleCoset.eq.mp (hx.unique hg)
    apply ng
    simpa only [mul_assoc] using P.H.mul_mem ((mem_normalizer_iff''.mp x.property a).mp ha) hb


include n u in
/-- Each scalar solution of dρ = ψˣ gives a unique invertible simple
class supported on xH and conversely determines its label there. -/
theorem realize_scalar (e : Trivializes Ω P.ψ x ρ) :
    ∃! i : SimpleClass (Bimod P.alg P.alg),
      IsTensorInvertible i.rep ∧ HasDegree i.rep x.val ∧ ActsBy i.rep x ρ := by
  obtain ⟨r,act,irr,uniq⟩ := simple_classification x.val n u
  obtain ⟨i,⟨f⟩,unique⟩ := uniq k (scalarAction n u e) (scalarAction_irred e n u)
  have d : Module.finrank k (fiber i.rep x.val) = 1 :=
    f.equiv.finrank_eq.trans (Module.finrank_self k)
  refine ⟨i,⟨invertible_of_line d,Module.nontrivial_of_finrank_pos (by rw [d]; decide),?_⟩,?_⟩
  · intro h v
    apply f.equiv.injective
    erw [← act i (MulOpposite.op (atNormalizer x h)),f.comm,map_smul]
    rfl
  · rintro j ⟨inv,hx,l⟩
    let : Module.Finite k (fiber j.rep x.val) := j.rep.X.property.2 _
    let g : fiber j.rep x.val ≃ₗ[k] k := LinearEquiv.ofFinrankEq _ _
      ((line_rank inv hx).trans (Module.finrank_self k).symm)
    apply unique j
    refine ⟨⟨g,fun s v => ?_⟩⟩
    change g ((r j).act s v) = (ρ s.unop.val : k) • g v
    rw [act,← map_smul]
    exact congrArg g (l s.unop.val v)

end CatLib.GelakiNaidu
