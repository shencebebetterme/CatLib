/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:09:45 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.SelfDualColumns
public import CatLib.Classification.RankFive.Quadratic.ColumnMoments

/-! # Rational codegree orbits and power sums on real columns -/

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


private theorem parity {x y z : ℂ} (hx : IsIntegral ℤ x)
    (hy : IsIntegral ℤ y) (hz : IsIntegral ℤ z) {t u : ℤ}
    (tr : (t:ℂ) = x+y+z) (sq : (u:ℂ) = x^2+y^2+z^2) :
    (t-u)%2 = 0 := by
  have e : ((t^2-u:ℤ):ℂ) = 2*(x*y+x*z+y*z) := by
    push_cast
    rw [tr,sq]
    ring
  have integ := ((hx.mul hy).add (hx.mul hz)).add (hy.mul hz)
  obtain ⟨k,hk⟩ := integer_of_fixed_complex integ (by
    intro σ
    apply mul_left_cancel₀ (two_ne_zero (α:=ℂ))
    rw [← e]
    have w := congrArg σ e
    rw [map_intCast,map_mul,map_ofNat] at w
    exact w.symm)
  rw [← hk] at e
  have w : t^2-u = 2*k := by exact_mod_cast e
  have := Int.sq_emod_four t
  omega

private theorem congr_sub {x t u : ℤ} (p : (t-u)%2 = 0) :
    (t-x-(u-x^2))%2 = 0 := by
  have := Int.sq_emod_four x
  omega

namespace Frame
variable [Fintype (GrothendieckRing C →+* ℂ)]
variable {S : Frame C} {χ ψ ξ : GrothendieckRing C →+* ℂ}

theorem Triple.powers (T : S.Triple χ ψ ξ) (i : I) (k : ℕ) :
    ∃ a : ℤ, (a:ℂ) = χ (of i.rep)^k + ψ (of i.rep)^k + ξ (of i.rep)^k := by
  obtain ⟨a,h⟩ := S.rest_integer (fun ρ => ρ (of i.rep)^k)
    (fun ρ => (grothendieck_character_isIntegral ρ _).pow k)
    (fun σ ρ => (map_pow σ (ρ (of i.rep)) k).symm)
  exact ⟨a,h.trans (T.sum _)⟩

theorem Triple.power_sums (T : S.Triple χ ψ ξ) (i : I) {x y z : ℝ}
    (hx : χ (of i.rep) = x) (hy : ψ (of i.rep) = y) (hz : ξ (of i.rep) = z) :
    ∃ t u v : ℤ, (t:ℝ) = x+y+z ∧ (u:ℝ) = x^2+y^2+z^2 ∧
       (v:ℝ) = x^3+y^3+z^3 ∧ (t-u)%2 = 0 := by
  obtain ⟨t,a⟩ := T.powers i 1
  obtain ⟨u,b⟩ := T.powers i 2
  obtain ⟨v,c⟩ := T.powers i 3
  simp only [pow_one] at a
  have p := parity (grothendieck_character_isIntegral _ _)
    (grothendieck_character_isIntegral _ _) (grothendieck_character_isIntegral _ _) a b
  rw [hx,hy,hz] at a b c
  exact ⟨t,u,v,by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c,p⟩

omit [Fintype (GrothendieckRing C →+* ℂ)] in
theorem real_entry (χ : R) {i : I} (e : fusionDualClass ℂ i = i) :
    χ (of i.rep) = ((χ (of i.rep)).re:ℂ) :=
  (Complex.conj_eq_iff_re.mp ((character_dualClass_eq_conjugate χ i).symm.trans (by rw [e]))).symm


theorem Triple.no_triple (T : S.Triple χ ψ ξ) {f : ℕ} (hχ : dualCodegree χ = f)
    (hψ : dualCodegree ψ = f) (hξ : dualCodegree ξ = f)
    (spec : (⟨f,f,f,S.c⟩ : Spectrum) ∈ tripleCases) : False := by
  obtain ⟨i,hi,e⟩ := S.self_dual_nonunit
  obtain ⟨W⟩ := T.column hχ hψ hξ i hi (real_entry χ e) (real_entry ψ e) (real_entry ξ e)
  obtain ⟨_,_,_,t,u,v,par⟩ :=
    T.power_sums i (real_entry χ e) (real_entry ψ e) (real_entry ξ e)
  exact W.triple_exclusion spec t u v par

theorem Triple.no_pair (T : S.Triple χ ψ ξ) {f h : ℕ} (hχ : dualCodegree χ = f)
    (hψ : dualCodegree ψ = h) (hξ : dualCodegree ξ = h) (ne : f ≠ h)
    (spec : (⟨f,h,h,S.c⟩ : Spectrum) ∈ pairCases) : False := by
  choose z hz using T.integral hχ (by rw [hψ]; exact_mod_cast ne.symm)
    (by rw [hξ]; exact_mod_cast ne.symm)
  have nz := (S.mem_rest.mp (T.mem.mpr (Or.inl rfl))).1
  obtain ⟨i,hi,e,sel⟩ := S.select hχ h nz z hz
  have eq : χ (of i.rep) = ((z i : ℝ):ℂ) := by rw [Complex.ofReal_intCast,hz]
  obtain ⟨W⟩ := T.column hχ hψ hξ i hi eq (real_entry ψ e) (real_entry ξ e)
  obtain ⟨t,u,_,a,b,_,par⟩ := T.power_sums i eq (real_entry ψ e) (real_entry ξ e)
  apply W.pair_exclusion (t:=t-z i) (u:=u-(z i)^2) spec sel _ _ (congr_sub par)
  · push_cast
    linarith only [a]
  · push_cast
    linarith only [b]

theorem Triple.no_distinct (T : S.Triple χ ψ ξ) {f g h : ℕ}
    (hχ : dualCodegree χ = f) (hψ : dualCodegree ψ = g) (hξ : dualCodegree ξ = h)
    (fg : f < g) (gh : g < h)
    (spec : (⟨f,g,h,S.c⟩ : Spectrum) ∈ distinctCases) : False := by
  have fh := fg.trans gh
  choose x hx using T.integral hχ (by rw [hψ]; exact_mod_cast fg.ne')
    (by rw [hξ]; exact_mod_cast fh.ne')
  choose y hy using T.swap.integral hψ (by rw [hχ]; exact_mod_cast fg.ne)
    (by rw [hξ]; exact_mod_cast gh.ne')
  choose z hz using T.cycle.integral hξ (by rw [hχ]; exact_mod_cast fh.ne)
    (by rw [hψ]; exact_mod_cast gh.ne)
  refine distinct_impossible S.nonunit_card spec (fun i => x i.val) (fun i => y i.val) (fun i => z i.val)
    (integer_norm hχ x hx) (integer_norm hψ y hy) (integer_norm hξ z hz) ?_
  intro i
  obtain ⟨W⟩ := T.column hχ hψ hξ i.val i.property
    (x:=(x i.val:ℝ)) (y:=(y i.val:ℝ)) (z:=(z i.val:ℝ))
    (by rw [hx,Complex.ofReal_intCast]) (by rw [hy,Complex.ofReal_intCast])
    (by rw [hz,Complex.ofReal_intCast])
  exact W.distinct

end Frame

end CatLib.RankFive.Quadratic
