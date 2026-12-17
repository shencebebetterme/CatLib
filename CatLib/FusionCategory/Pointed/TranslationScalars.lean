/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:31:39 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SubgroupActions

/-! # The conjugation correction from three bimodule associativity laws -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P Q : SubgroupDatum h}
local notation "T" => TwistedGradedVec ω h
local notation "A" => P.alg
local notation "B" => Q.alg

section
variable {H L : Subgroup G} {x : G} (hx : H = L.map (MulAut.conj x).toMonoidHom)

def back : H →* L where
  toFun a := ⟨rightConjugation x a,by
    obtain ⟨b,hb,e⟩ := show a.val ∈ L.map (MulAut.conj x).toMonoidHom from hx ▸ a.property
    rw [← e]
    simpa [rightConjugation,mul_assoc] using hb⟩
  map_one' := Subtype.ext (map_one (rightConjugation x))
  map_mul' a b := Subtype.ext (map_mul (rightConjugation x) a.val b.val)

omit [Finite G] in
theorem slide (a : H) : a.val*x = x*(back hx a).val := by
  change a.val*x = x*rightConjugation x a
  simp [rightConjugation,← mul_assoc]

end

variable {x : G} (hx : P.H = Q.H.map (MulAut.conj x).toMonoidHom)
local notation "π" => back hx

/-- On one-dimensional fibers a left translation differs from the corresponding
right translation by a scalar. Their ratios trivialize the corrected quotient. -/
theorem translation_scalars (M : Bimod P.alg Q.alg)
    (dim : ∀ b : Q.H, Module.finrank k (fiber M (x*b.val)) = 1)
    {v : fiber M x} (hv : v ≠ 0) :
    ∃ s : P.H → kˣ, ∀ a b, P.ψ a b * s (a*b) = s a * s b *
      (conjugationCochain ω x a b * Q.ψ (π a) (π b)) := by
  have exists_scalar (a : P.H) : ∃ u : kˣ,
      left M a (slide hx a) v = (u : k) • right M (π a) rfl v := by
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _
      (right_ne_zero M (π a) rfl hv)).mp (dim (π a)) (left M a (slide hx a) v)
    have nz : c ≠ 0 := by
      rintro rfl
      exact left_ne_zero M a (slide hx a) hv (hc.symm.trans (zero_smul _ _))
    exact ⟨Units.mk0 c nz,hc.symm⟩
  choose s hs using exists_scalar
  refine ⟨s,fun a b => ?_⟩
  have q : x*(π a).val*(π b).val = x*(π (a*b)).val := by rw [map_mul,mul_assoc]; rfl
  have p : a.val*(x*(π b).val) = x*(π (a*b)).val := by rw [← mul_assoc,slide hx a,q]
  have r : x*((π a)*(π b)).val = x*(π (a*b)).val := by rw [map_mul]
  have z := left_assoc M a b (slide hx b) p (slide hx (a*b)) v
  have m := middle_assoc M a (π b) (slide hx a) q rfl p v
  rw [hs a,right_smul,right_assoc M _ _ rfl q r] at m
  rw [hs (a*b),hs b,left_smul,← inv_smul_smul₀ (Units.ne_zero (ω a x (π b)))
    (left M a p (right M (π b) rfl v)),← m] at z
  simp only [← map_mul (back hx) a b] at z
  simp only [smul_smul] at z
  have eq := smul_left_injective k (right_ne_zero M (π (a*b)) rfl hv) z
  apply Units.ext
  simp only [Units.val_mul,conjugationCochain,div_eq_mul_inv,Units.val_inv_eq_inv_val]
  rw [eq]
  change _ = _ * ((ω a b x : k) * (ω x (π a) (π b) : k) * (ω a x (π b) : k)⁻¹ * (Q.ψ (π a) (π b) : k))
  ac_rfl

end CatLib.TwistedGradedVec.SubgroupDatum
