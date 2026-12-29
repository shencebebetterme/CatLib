/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:36:07 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.CenterThree

/-! # Three-rows in positive quadratic rank five -/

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

private theorem selected_equal {x y z : ℝ}
    (cost : 9 * (2^2 + 2^2 + (x^2 + y^2 + z^2)) ≤ 54 + 18 * (x+y)) :
    x = 1 ∧ y = 1 ∧ z = 0 := by
  have sum : (x-1)^2 + (y-1)^2 + z^2 ≤ 0 := by linarith only [cost]
  have a : (x-1)^2 = 0 := by linarith [sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg z]
  have b : (y-1)^2 = 0 := by linarith [sq_nonneg (y-1),sq_nonneg z]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp a),sub_eq_zero.mp (sq_eq_zero_iff.mp b),
    sq_eq_zero_iff.mp (by linarith [sq_nonneg z])⟩

private theorem selected_single {a b : ℤ} (sum : a + b + b = 1)
    (cost : 9 * (1^2 + 1^2 + ((a:ℝ)^2 + (b:ℝ)^2 + (b:ℝ)^2)) ≤ 27 + 18 * a) :
    a = 1 ∧ b = 0 := by
  have h : (a:ℝ) = 1 - 2*b := by exact_mod_cast (show a = 1-2*b by omega)
  rw [h] at cost
  have p : (b:ℝ)^2 < 1 := by linarith only [cost]
  have : b^2 < 1 := by exact_mod_cast p
  have : b^2 = 0 := by have := sq_nonneg b; omega
  have := sq_eq_zero_iff.mp this
  omega

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}
variable {χ ψ ξ : GrothendieckRing C →+* ℂ}

private theorem Triple.no_average (T : S.Triple χ ψ ξ)
    (hχ : dualCodegree χ = 3) (hψ : dualCodegree ψ = 3)
    (eq : 4 * (D:ℂ) = 3 * (2 * (D/(dualCodegree d)) + 2 * (D/(dualCodegree S.other)) +
      (1 * (D/(dualCodegree χ)) + 1 * (D/(dualCodegree ψ)) + 0 * (D/(dualCodegree ξ))))) :
    False := by
  have sum := T.mass
  rw [fp_codegree,S.other_codegree,hχ,hψ,←S.top] at eq
  rw [ConjugatePair.mass,hχ,hψ] at sum
  push_cast at sum
  have u : (S.P.hi:ℂ) ≠ 0 := by exact_mod_cast S.P.hi_pos.ne'
  have v : (S.P.lo:ℂ) ≠ 0 := by exact_mod_cast S.P.lower_pos.ne'
  have z : (3:ℂ) * (1/(S.P.lo:ℂ)+1/(S.P.hi:ℂ)) = 1 := by
    simp only [zero_mul,add_zero,one_mul] at eq
    field_simp at eq ⊢
    linear_combination -eq / 2
  have y : 1 / dualCodegree ξ = 0 := by linear_combination sum - z/3
  exact (one_div_ne_zero (by
    exact fun e => (dualCodegree_positive ξ).ne' (congrArg Complex.re e))) y

end Frame

open FusionCenter
attribute [local instance] centerRigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep:ℂ))
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
variable {χ ψ ξ : GrothendieckRing C →+* ℂ}
local notation "L" => SimpleClass (Center C)
local notation "A" => characterLabel p hs
local notation "r" => ribbonCenterOfSpherical ℂ p hs
local notation "M" => centerNormalizedS p (r)
local notation "t" => twistScalar ℂ (r)

local notation "B" => restrictedRow
local notation "X" => SphericalCharacter.centralObject p hs

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}

include hs hp in
theorem Triple.no_double (T : S.Triple χ ψ ξ)
    (hx : dualCodegree χ = 3) (hy : dualCodegree ψ = 3) : False := by
  have ix := S.three_integral hx
  have iy := S.three_integral hy
  let β (i : L) := B χ i + B ψ i
  have v : β (A d) = 2 := by
    change χ (of (X d).1) + ψ (of (X d).1) = 2
    rw [line_three_perron p hs hp hx,line_three_perron p hs hp hy]; norm_num
  have w : β (A S.other) = 2 := by
    change χ (of (X S.other).1) + ψ (of (X S.other).1) = 2
    rw [line_three_other p hs hp S hx,line_three_other p hs hp S hy]; norm_num
  have real (i : L) : ((β i).re:ℂ) = β i := Complex.conj_eq_iff_re.mp (by
    simp only [β,map_add,restrictedRow.real ix,restrictedRow.real iy])
  obtain ⟨cost,sat⟩ := restrictedRow.double p hs S.rank ix iy hx hy T.left
  change 9 * ∑ ρ : R, (β (A ρ)).re ^ 2 ≤
    54 + 18 * ((β (A χ)).re + (β (A ψ)).re) at cost
  rw [T.full_sum,v,w,show (2:ℂ).re = 2 by norm_num] at cost
  obtain ⟨x,y,z⟩ := selected_equal cost
  have x' : β (A χ) = 1 := by rw [← real,x,Complex.ofReal_one]
  have y' : β (A ψ) = 1 := by rw [← real,y,Complex.ofReal_one]
  have z' : β (A ξ) = 0 := by rw [← real,z,Complex.ofReal_zero]

  have eq : 9 * ∑ ρ : R, (β (A ρ)).re ^ 2 =
      54 + 18 * ((β (A χ)).re + (β (A ψ)).re) := by
    rw [T.full_sum,v,w,x,y,z]; norm_num
  have a := (S.mem_rest.mp (T.mem.mpr (Or.inl rfl))).1
  have c := (S.mem_rest.mp (T.mem.mpr (Or.inr (Or.inl rfl)))).1
  have h : 4 * (D:ℂ) = 3 * ∑ ρ : R, β (A ρ) * B d (A ρ) :=
    (restrictedRow.pairing p hs hp ix iy hx hy a c).symm.trans (sat eq _)
  have fp (ρ : R) : B d (A ρ) = (D:ℂ) / dualCodegree ρ := line_perron p hs hp ρ
  rw [T.full_sum,v,w,x',y',z'] at h
  simp only [fp] at h
  exact T.no_average hx hy h

end Frame

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)] {S : Frame C}
variable {N : Ideal (integralClosure ℤ ℂ)}

include hs hp in
theorem Triple.no_equal_partner (T : S.Triple χ ψ ξ)
    (u : N.under ℤ = Ideal.span {(3:ℤ)}) (red : SameReduction N χ ψ)
    (hx : dualCodegree χ = 3) (e : χ (of (X ψ).1) = χ (of (X ξ).1)) : False := by
  have ix := S.three_integral hx
  obtain ⟨a,ha⟩ := integral_eval ix (X χ).1
  obtain ⟨b,hb⟩ := integral_eval ix (X ψ).1
  have sum := T.three_sum p hs hp hx
  rw [← e,ha,hb] at sum
  have cost := restrictedRow.single p hs S.rank ix hx
  have v : B χ (A d) = 1 := line_three_perron p hs hp hx
  have w : B χ (A S.other) = 1 := line_three_other p hs hp S hx
  have x : B χ (A χ) = a := ha
  have y : B χ (A ψ) = b := hb
  have z : B χ (A ξ) = b := e.symm.trans hb
  rw [T.full_sum,v,w,x,y,z,Complex.one_re,Complex.intCast_re,Complex.intCast_re] at cost
  obtain ⟨rfl,rfl⟩ := selected_single (by exact_mod_cast sum) cost
  exact avoid_zero_partner p hs hx u red (by simpa using ha) (by simpa using hb)

include hs hp in
theorem rational_inert (S : Frame C) (proj : S.P.gap^2 ≤ 1/S.c)
    (rat : ∀ ρ ∈ S.rest, S.τ (dualCodegree ρ) = dualCodegree ρ)
    (χ : R) (mem : χ ∈ S.rest) (hx : dualCodegree χ = 3) : 12 ≤ S.c := by
  by_contra! e
  have disc : S.c = 5 ∨ S.c = 8 := by have := discr_split S.discr; omega
  obtain ⟨N,m,u⟩ := prime_above Nat.prime_three
  norm_num at u
  obtain ⟨ψ,y,ne,red⟩ := S.rest_partner disc m u mem (S.three_integral hx)
    (f:=3) (by simpa using hx) (by decide) (by decide)
  obtain ⟨ξ,T⟩ := complete mem y ne.symm
  obtain ⟨g,hy,_⟩ := S.natural (rat ψ y)
  obtain ⟨k,hz,_⟩ := S.natural (rat ξ (T.mem.mpr (Or.inr (Or.inr rfl))))
  rcases T.pair_or_integral hx with pair|⟨iy,iz⟩
  · exact T.no_equal_partner p hs hp u red hx (equal_partner p hs S hx hy pair)
  · exact T.no_rational_partner p hs hp proj disc m u red hx iy iz hy hz

end Frame

end CatLib.RankFive.Quadratic
