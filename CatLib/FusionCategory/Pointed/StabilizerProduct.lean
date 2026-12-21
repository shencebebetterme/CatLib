/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 12:55:32 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BalancedFibres
public import CatLib.FusionCategory.Pointed.Indicators.StabilizerCharacter

/-! # Products of homogeneous eigenvectors on normalizer cosets -/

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

/-- Compare left translation with the right translation to the same degree. -/
def BasedEigen (M : Bimod P.alg P.alg) (x : N) (h : P.H) (r : kˣ) (v : fiber M x.val) : Prop :=
  left M h rfl v = (r : k) • right M (conj x h) (slide x h) v

variable {M Q : Bimod P.alg P.alg} {x y : normalizer (P.H : Set G)} {h : P.H} {r s : kˣ}

theorem BasedEigen.mul {v : fiber M x.val} {w : fiber Q y.val}
    (l : BasedEigen M x h r v) (m : BasedEigen Q y (conj x h) s w) :
    BasedEigen (M.tensorBimod Q) (x*y) h (theta Ω x y h * r * s)
      (pair M Q rfl v w) := by
  let a := conj x h
  let b := conj y a
  have q : h.val*x.val*y.val = h.val*(x*y).val := mul_assoc ..
  have t : x.val*(a.val*y.val) = h.val*(x*y).val := by rw [← mul_assoc,slide,q]
  have j : (x*y).val*b.val = h.val*(x*y).val := by simp only [b,a,← conj_mul]; exact slide _ _
  have f := pair_left M Q h rfl q rfl rfl v w
  unfold BasedEigen at l m ⊢
  rw [l,pair_smul_left,pair_balance M Q a (slide x h) q rfl t,m,pair_smul_right] at f
  apply smul_right_injective _ (Units.ne_zero (ω h x y))
  dsimp only
  rw [← f]
  simp only [conj_mul]
  rw [pair_right M Q b rfl j (slide y a) t]
  simp only [theta,doubleTheta,right_conj,← Subgroup.coe_mul,conj_mul,
    smul_smul,Units.val_mul,Units.val_div_eq_div_val,Units.val_inv_eq_inv_val]
  congr 1
  field_simp
  rfl

theorem BasedEigen.translate {v : fiber M x.val} (l : BasedEigen M x h r v) (a : P.H) :
    BasedEigen M (x*lift a) h (theta Ω x (lift a) h * regular P.ψ a (conj x h) * r)
      (right M a rfl v) := by
  let b := conj x h
  let c := conj (lift a) b
  have q : h.val*x.val*a.val = h.val*(x*lift a).val := mul_assoc ..
  have t : x.val*(b*a).val = h.val*(x*lift a).val := by
    rw [Subgroup.coe_mul,← mul_assoc,slide,q]
  have j : (x*lift a).val*c.val = h.val*(x*lift a).val := by
    simp only [c,b,← conj_mul]; exact slide _ _
  have z : a*c = b*a := Subtype.ext (slide (lift a) b)
  have f := middle_assoc M h a rfl q rfl rfl v
  unfold BasedEigen at l ⊢
  rw [l,right_smul,right_assoc M b a (slide x h) q t] at f
  apply smul_right_injective _ (Units.ne_zero (ω h x a))
  dsimp only
  rw [← f]
  simp only [conj_mul]
  rw [right_assoc M a c rfl j (by rw [z];exact t)]
  simp only [theta,regular,doubleTheta,right_conj,← Subgroup.coe_mul,conj_mul,
    smul_smul,Units.val_mul,Units.val_div_eq_div_val,Units.val_inv_eq_inv_val,z]
  congr 1
  field_simp
  simp only [b,c,lift]
  ring

end CatLib.GelakiNaidu
