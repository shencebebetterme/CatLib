/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:57:23 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerProduct
public import CatLib.FusionCategory.Pointed.BalancedNonzero

/-! # Scalar coordinates of invertible subgroup bimodules -/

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

def atNormalizer (x : N) (h : P.H) : stabilizerAt P.H x.val :=
  ⟨h,(conj x h).property⟩

/-- The scalar label specified by equation (2). -/
def ActsBy (M : Bimod P.alg P.alg) (x : N) (ρ : P.H → kˣ) : Prop :=
  ∀ h (v : fiber M x.val), stabilizerAction M x.val (atNormalizer x h) v = (ρ h : k) • v

include n u in
theorem right_identity {g : G} (v : fiber M g) :
    right M 1 (mul_one g) v = v := by
  apply right_injective M 1 (mul_one g)
  change right M 1 (mul_one g) (right M 1 (mul_one g) v) = right M 1 (mul_one g) v
  rw [right_assoc M 1 1 (mul_one g) (mul_one g) (by simp)]
  simp only [Subgroup.coe_one,n.right,u,Units.val_one,one_smul,mul_one]

omit [Finite G] in
theorem back_atNormalizer (h : P.H) : back x.val (atNormalizer x h) = (conj x h)⁻¹ := by
  ext
  simp [back,atNormalizer,conj_val,mul_assoc]

include n u in
theorem acts_iff {ρ : P.H → kˣ} :
    ActsBy M x ρ ↔ ∀ h (v : fiber M x.val),
      BasedEigen M x h (ρ h / shift Ω P.ψ x h) v := by
  unfold ActsBy
  apply forall_congr'
  intro h
  apply forall_congr'
  intro v
  let a := conj x h
  have z : h.val*x.val*a.val⁻¹ = x.val := by rw [← slide];simp [a]
  change right M (back x.val (atNormalizer x h)) (back_slide x.val _) (left M h rfl v) = _ ↔ _
  simp only [back_atNormalizer]
  have w : right M a⁻¹ z ((↑(ρ h / shift Ω P.ψ x h) : k) • right M a (slide x h) v) =
      (ρ h : k) • v := by
    rw [right_smul,right_assoc M a a⁻¹ (slide x h) z (by simp)]
    simp only [mul_inv_cancel,right_identity n u,smul_smul,shift,returnFactor,a,Subgroup.coe_inv,
      Units.val_div_eq_div_val,Units.val_inv_eq_inv_val]
    congr 1
    field_simp
  rw [← w]
  exact (right_injective M a⁻¹ z).eq_iff

theorem line_rank (i : IsTensorInvertible M) (hx : HasDegree M x.val) :
    Module.finrank k (fiber M x.val) = 1 := by
  simpa using hx.finrank_of_invertible i x.val

theorem exists_scalar (i : IsTensorInvertible M) (hx : HasDegree M x.val) :
    ∃! ρ, ActsBy M x ρ := by
  let : Nontrivial (fiber M x.val) := hx
  let : Module.Finite k (fiber M x.val) := M.X.property.2 _
  obtain ⟨v,nv⟩ := exists_ne (0 : fiber M x.val)
  have span := (finrank_eq_one_iff_of_nonzero' v nv).mp (line_rank i hx)
  let L' (h : P.H) := stabilizerAction M x.val (atNormalizer x h)
  choose c hc using fun h => span (L' h v)
  have nz (h : P.H) : c h ≠ 0 := by
    intro e
    exact nv ((L' h).injective (by rw [← hc,e,zero_smul,map_zero]))
  refine ⟨fun h => Units.mk0 (c h) (nz h),?_,?_⟩
  · intro h w
    obtain ⟨d,rfl⟩ := span w
    change L' h (d • v) = c h • d • v
    rw [map_smul,← hc,smul_comm]
  · intro ρ r
    funext h
    exact Units.ext (smul_left_injective k nv ((r h v).symm.trans (hc h).symm))

include n u in
/-- Multiplication on the scalar labels of (2), on the actual balanced
tensor product, with any choice xy a of the new representative. -/
theorem ActsBy.product {ρ τ : P.H → kˣ} (i : IsTensorInvertible M) (j : IsTensorInvertible Q)
    (hx : HasDegree M x.val) (hy : HasDegree Q y.val)
    (l : ActsBy M x ρ) (m : ActsBy Q y τ) (a : P.H) :
    ActsBy (M.tensorBimod Q) (x*y*lift a)
      (fun h => correctedBeta Ω P.ψ x y a h * ρ h * τ (conj x h)) := by
  let Z := M.tensorBimod Q
  let z := x*y*lift a
  let : Nontrivial (fiber Q y.val) := hy
  obtain ⟨w,nw⟩ := exists_ne (0 : fiber Q y.val)
  obtain ⟨v,nv⟩ := exists_pair_ne_zero hx i nw
  let t : fiber Z z.val := right Z a rfl (pair M Q rfl v w)
  have nt : t ≠ 0 := right_ne_zero Z a rfl nv
  have hz : HasDegree Z z.val := ⟨t,0,nt⟩
  have dim := line_rank (x := z) (M := Z) (i.tensor j) hz
  let : Module.Finite k (fiber Z z.val) := Z.X.property.2 _
  apply (acts_iff n u).mpr
  intro h d
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' t nt).mp dim d
  have b := (((acts_iff n u).mp l h v).mul ((acts_iff n u).mp m (conj x h) w)).translate a
  have eq : correctedBeta Ω P.ψ x y a h * ρ h * τ (conj x h) / shift Ω P.ψ z h =
      theta Ω (x*y) (lift a) h * regular P.ψ a (conj (x*y) h) *
        (theta Ω x y h * (ρ h / shift Ω P.ψ x h) * (τ (conj x h) / shift Ω P.ψ y (conj x h))) := by
    apply Additive.ofMul.injective
    simp only [correctedBeta,z,ofMul_mul,ofMul_div]
    abel
  unfold BasedEigen
  rw [eq,left_smul,right_smul,smul_comm _ c]
  exact congrArg (c • ·) b

end CatLib.GelakiNaidu
