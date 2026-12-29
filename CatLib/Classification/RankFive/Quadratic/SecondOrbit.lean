/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:16:55 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.Complement
public import CatLib.Classification.RankFive.Quadratic.NormDivisibility

/-! # A second Galois orbit with distinct codegrees -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}

/-- When a complementary codegree is not rational, one orbit has
size two and the last row is integral. -/
structure Second (S : Frame C) where
  χ : GrothendieckRing C →+* ℂ
  ψ : GrothendieckRing C →+* ℂ
  ξ : GrothendieckRing C →+* ℂ
  triple : S.Triple χ ψ ξ
  partner : S.τ.toRingHom.comp χ = ψ
  H : ConjugatePair S.c
  hi : dualCodegree χ = H.hi
  lo : dualCodegree ψ = H.lo
  order : H.lo < H.hi
  f : ℕ
  lower : 3 ≤ f
  third : dualCodegree ξ = f
  integral : isIntegralRow ξ

omit [Fintype (GrothendieckRing C →+* ℂ)] in
private theorem real_codegree (χ : R) : ((dualCodegree χ).re : ℂ) = dualCodegree χ := by
  rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]

theorem second_of_irrational {ρ : R} (hρ : ρ ∈ S.rest)
    (irr : S.τ (dualCodegree ρ) ≠ dualCodegree ρ) : Nonempty (Second S) := by
  have mem (χ : R) : dualCodegree χ ∈ K :=
    ordinaryCodegree_conjugate_mem_dimensionField χ .refl
  have partner (χ : R) : dualCodegree (S.τ.toRingHom.comp χ) =
      S.τ (dualCodegree χ) := dualCodegree_comp _ _
  have nr : (dualCodegree (S.τ.toRingHom.comp ρ)).re ≠ (dualCodegree ρ).re :=
    fun e => irr (by rw [← partner,← real_codegree _,e,real_codegree])
  obtain ⟨χ,hχ,order⟩ : ∃ χ ∈ S.rest,
      (dualCodegree (S.τ.toRingHom.comp χ)).re < (dualCodegree χ).re := by
    rcases lt_or_gt_of_ne nr with h|h
    · exact ⟨ρ,hρ,h⟩
    · refine ⟨_,S.rest_stable hρ S.σ,?_⟩
      change (dualCodegree (S.τ.toRingHom.comp (S.τ.toRingHom.comp ρ))).re <
        (dualCodegree (S.τ.toRingHom.comp ρ)).re
      rwa [partner,partner,(trace_conjugate S.pair (mem ρ)).2,← partner]
  let ψ := S.τ.toRingHom.comp χ
  change (dualCodegree ψ).re < (dualCodegree χ).re at order
  have hψ : ψ ∈ S.rest := S.rest_stable hχ S.σ
  have ne : dualCodegree ψ ≠ dualCodegree χ :=
    fun e => order.ne (congrArg Complex.re e)
  obtain ⟨ξ,T⟩ := complete hχ hψ (fun e => ne (congrArg _ e.symm))
  have e : S.τ (dualCodegree χ) = dualCodegree ψ := (partner _).symm
  have g : S.τ (dualCodegree ψ) = dualCodegree χ := by
    rw [← e,(trace_conjugate S.pair (mem χ)).2]
  have v : S.τ (dualCodegree ξ) = dualCodegree ξ := by
    obtain ⟨t,w⟩ := S.rest_integer dualCodegree (fun ζ => (ordinaryCodegree_isDNumber ζ).1)
      (fun σ ζ => dualCodegree_comp _ _)
    rw [T.sum] at w
    have q := congrArg S.τ w
    rw [map_intCast,map_add,map_add,e,g,w,add_comm (dualCodegree ψ)] at q
    exact (add_left_cancel q).symm
  obtain ⟨f,hf,lower⟩ := S.natural v
  have hi : dualCodegree χ ≠ f := by
    intro eq
    apply ne
    rw [← e,eq,map_natCast]
  have lo : dualCodegree ψ ≠ f := by
    intro eq
    apply hi
    rw [← g,eq,map_natCast]
  obtain ⟨H,a,b,_⟩ := positive_pair S.pair S.sf S.large S.radical S.anti
    (x:=(dualCodegree χ).re) (y:=(dualCodegree ψ).re) (by rw [real_codegree]; exact mem _)
    (by rw [real_codegree]; exact (ordinaryCodegree_isDNumber _).1)
    (by rw [real_codegree,e,real_codegree]) (dualCodegree_positive _) order.le
  exact ⟨χ,ψ,ξ,T,rfl,H,by rw [a,real_codegree],by rw [b,real_codegree],
    by rwa [a,b],f,lower,hf,T.cycle.integral hf hi lo⟩

end Frame

namespace Frame.Second
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C} (B : Second S)

theorem swap : S.τ (dualCodegree B.χ) = dualCodegree B.ψ := by
  rw [← B.partner,dualCodegree_comp]
  rfl

theorem swap_back : S.τ (dualCodegree B.ψ) = dualCodegree B.χ := by
  rw [← B.swap,(trace_conjugate S.pair
    (show dualCodegree B.χ ∈ K from ordinaryCodegree_conjugate_mem_dimensionField _ .refl)).2]

theorem norm : dualCodegree B.χ * dualCodegree B.ψ = B.H.norm := by
  rw [B.hi,B.lo]
  exact_mod_cast B.H.product

theorem norm_dvd : B.H.norm ∣ S.P.norm :=
  S.norm_dvd B.χ (by rw [B.swap,B.norm])

theorem unit_eq : UnitEquation B.H := by
  have mem : dualCodegree B.χ ∈ K := ordinaryCodegree_conjugate_mem_dimensionField _ .refl
  have dn := ordinaryCodegree_isDNumber B.χ
  have hcon := B.swap
  rw [B.hi] at mem dn hcon
  rw [B.lo] at hcon
  obtain ⟨u,v,h,a,b,g,_⟩ := complementary_unit S.pair S.sf S.large S.radical S.anti
    mem dn hcon B.H.lower_pos B.order
  exact ⟨u,v,h,a,b,g⟩

theorem mass : S.P.mass + B.H.mass = 1 - 1/(B.f:ℝ) := by
  have t := B.triple.mass
  rw [B.hi,B.lo,B.third,add_comm (1/(B.H.hi:ℂ))] at t
  apply Complex.ofReal_injective
  change ((S.P.mass + (1/B.H.lo + 1/B.H.hi) : ℝ):ℂ) = _
  push_cast at t ⊢
  linear_combination t

/-- The two integral traces of a simple value and its product with
the codegree recover the value in the quadratic field. -/
theorem mem (i : I) : B.χ (of i.rep) ∈ K := by
  obtain ⟨a,e⟩ := S.rest_integer (fun ρ => ρ (of i.rep))
    (fun ρ => grothendieck_character_isIntegral _ _) (fun _ _ => rfl)
  obtain ⟨b,h⟩ := S.rest_integer (fun ρ => ρ (of i.rep)*dualCodegree ρ)
    (fun ρ => (grothendieck_character_isIntegral _ _).mul (ordinaryCodegree_isDNumber _).1)
    (fun σ ρ => by rw [dualCodegree_comp,map_mul]; rfl)
  obtain ⟨u,w⟩ := B.integral i
  rw [B.triple.sum,w] at e
  rw [B.triple.sum,B.third,w] at h
  have p : dualCodegree B.χ ∈ K := ordinaryCodegree_conjugate_mem_dimensionField _ .refl
  have q : dualCodegree B.ψ ∈ K := ordinaryCodegree_conjugate_mem_dimensionField _ .refl
  have ne : dualCodegree B.χ - dualCodegree B.ψ ≠ 0 := by
    rw [B.hi,B.lo]
    exact sub_ne_zero.mpr (by exact_mod_cast B.order.ne')
  have eq : B.χ (of i.rep) =
      ((b:ℂ)-u*B.f-((a:ℂ)-u)*dualCodegree B.ψ)/(dualCodegree B.χ-dualCodegree B.ψ) := by
    rw [eq_div_iff ne,e,h]
    ring
  rw [eq]
  exact (K).div_mem ((K).sub_mem ((K).sub_mem ((K).intCast_mem _)
    ((K).mul_mem ((K).intCast_mem _) ((K).natCast_mem _)))
    ((K).mul_mem ((K).sub_mem ((K).intCast_mem _) ((K).intCast_mem _)) q))
    ((K).sub_mem p q)

theorem real (i : I) : conj (B.χ (of i.rep)) = B.χ (of i.rep) :=
  dimensionField_conjugates_real C ⟨_,B.mem i⟩ .refl

theorem other_real (i : I) : conj (B.ψ (of i.rep)) = B.ψ (of i.rep) := by
  rw [← B.partner]
  exact dimensionField_conjugates_real C ⟨_,B.mem i⟩ S.σ

def coordinates (i : I) : IntegerCoordinates S.c (B.χ (of i.rep)) (B.ψ (of i.rep)) := by
  rw [← B.partner]
  exact S.coords (B.mem i) (grothendieck_character_isIntegral _ _)

def coeff (i : I) : ℤ := (B.coordinates i).coeff

theorem trace_eq : (B.H.trace:ℤ) = (S.c:ℤ) * ∑ i : I, B.coeff i ^ 2 :=
  coeff_mass B.H _ _ B.triple.left B.hi B.lo B.real B.other_real B.coeff
    (fun i => (B.coordinates i).difference)

theorem trace_div : S.c ∣ B.H.trace := by
  exact_mod_cast (show (S.c:ℤ) ∣ (B.H.trace:ℤ) from ⟨_,B.trace_eq⟩)

end Frame.Second

end CatLib.RankFive.Quadratic
