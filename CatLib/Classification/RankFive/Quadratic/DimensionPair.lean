/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:59:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.TwoPairs
public import CatLib.Classification.RankFive.PerfectRows
public import CatLib.Classification.RankFive.Characters
public import CatLib.Classification.RankFive.DimensionField
public import CatLib.FusionCategory.Codegree.CharacterMoments
public import CatLib.FusionCategory.Dimension.WeakIntegralityIndex
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees
public import CatLib.FusionCategory.Indicators.PerronWeight
public import CatLib.FusionCategory.Sphericalization.DimensionPairSearch

/-!
# The Perron pair in quadratic degree

We choose the two embeddings once for the entire character table.
The positive root convention for the Frobenius–Perron codegree fixes
the sign of the reciprocal gap in (12.1) of S. Palcoux, *Grothendieck
rings of complex fusion categories: rank 5*.
-/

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

variable (C) in
/-- A quadratic Perron character and its nontrivial conjugate. -/
structure Frame where
  rank : Fintype.card (SimpleClass C) = 5
  pu : IsPseudoUnitary C
  perfect : Subsingleton (Skeleton C)ˣ
  irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ
  degree : Module.finrank ℚ (dimensionField C) = 2
  τ : ℂ ≃+* ℂ
  pair : ∀ z : dimensionField C,
    ((Algebra.trace ℚ (dimensionField C) z:ℚ):ℂ) = (z:ℂ) + τ z ∧
    ((Algebra.norm ℚ z:ℚ):ℂ) = (z:ℂ) * τ z
  m : ℕ
  large : 1 < m
  sf : Squarefree m
  radical : (Real.sqrt m:ℂ) ∈ dimensionField C
  anti : τ (Real.sqrt m:ℂ) = -(Real.sqrt m:ℂ)
  P : ConjugatePair (fundamentalDiscriminant m)
  top : P.hi = fusionGlobalFPDim (C:=C) ℂ
  bot : τ (fusionGlobalFPDim (C:=C) ℂ : ℂ) = P.lo
  ord : P.lo < P.hi

theorem frame_exists (rank : Fintype.card (SimpleClass C) = 5)
    (pu : IsPseudoUnitary C) (perfect : Subsingleton (Skeleton C)ˣ)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (degree : Module.finrank ℚ (dimensionField C) = 2) : Nonempty (Frame C) := by
  have ir : ¬ ∃ q : ℚ, (q:ℝ) = D := by
    rintro ⟨q,e⟩
    exact irr ((rational_globalFPDim_iff_over ℂ).mp ⟨q,e.symm⟩)
  have hm := globalFPDim_mem_dimensionField (C:=C)
  obtain ⟨τ,move,pair⟩ := quadratic_embedding_pair (K) degree hm (by
    rintro ⟨q,e⟩
    exact ir ⟨q,by exact_mod_cast e⟩)
  have ⟨a,b⟩ := pu
  have bounds := conjugate_intrinsicDimension_bounds a τ.toRatAlgEquiv
  rw [b] at bounds
  let y := (τ (D:ℂ)).re
  obtain ⟨(eq : (y:ℂ) = τ (D:ℂ)),(pos : 0 < y),(le : y ≤ D)⟩ := bounds
  have lt := lt_of_le_of_ne le (fun e => move (eq.symm.trans (by rw [e])))
  have int := (globalFPDim_isDNumber (C:=C)).1
  obtain ⟨m,large,sf,rad,anti⟩ := exists_squarefree_radical pair lt hm int eq.symm ir
  obtain ⟨P,top,bot,_⟩ := positive_pair pair sf large rad anti hm int eq.symm pos lt.le
  exact ⟨rank,pu,perfect,irr,degree,τ,pair,m,large,sf,rad,anti,P,top,
    eq.symm.trans (by rw [bot]),by rwa [bot,top]⟩


namespace Frame
variable (S : Frame C)

abbrev c := fundamentalDiscriminant S.m
abbrev σ := S.τ.toRatAlgEquiv
abbrev other := S.τ.toRingHom.comp d

theorem discr : S.c ∈ smallDiscriminants ∨ 26 ≤ S.c :=
  discr_range S.large S.sf

theorem five : 5 ≤ S.c := by
  have := discr_split S.discr
  omega

theorem move : S.τ (D:ℂ) ≠ D := by
  rw [S.bot,← S.top]
  exact_mod_cast S.ord.ne

theorem other_codegree : dualCodegree S.other = (S.P.lo:ℂ) := by
  rw [other,dualCodegree_comp,fp_codegree]
  exact S.bot

theorem distinct : S.other ≠ d := by
  intro e
  have h := congrArg dualCodegree e
  rw [other,dualCodegree_comp,fp_codegree] at h
  exact S.move h

theorem unit_eq : UnitEquation S.P := by
  have lt : S.P.lo < D := S.ord.trans_eq S.top
  obtain ⟨u,v,h,a,b,g,_⟩ := complementary_unit S.pair S.sf S.large S.radical S.anti
    globalFPDim_mem_dimensionField globalFPDim_isDNumber S.bot S.P.lower_pos lt
  exact ⟨u,v,by rwa [S.top],a,b,g⟩

attribute [local instance] dimensionField_isAbelianGalois

def involution : K ≃ₐ[ℚ] K := S.σ.restrictNormal K

theorem involution_apply (x : K) : (S.involution x : ℂ) = S.τ x :=
  AlgEquiv.restrictNormal_commutes S.σ (K) x

theorem involution_ne : S.involution ≠ 1 := by
  intro e
  have h := S.involution_apply ⟨_,globalFPDim_mem_dimensionField⟩
  rw [e] at h
  exact S.move h.symm

theorem image_or (σ : G) {x : ℂ} (mem : x ∈ K) : σ x = x ∨ σ x = S.τ x := by
  obtain ⟨t,n⟩ := S.pair ⟨x,mem⟩
  change (_:ℂ) = x + S.τ x at t
  change (_:ℂ) = x * S.τ x at n
  have u := congrArg σ t
  have v := congrArg σ n
  rw [map_ratCast,t,map_add] at u
  rw [map_ratCast,n,map_mul] at v
  suffices (σ x-x) * (σ x-S.τ x) = 0 from by simpa only [mul_eq_zero,sub_eq_zero] using this
  linear_combination v - σ x * u

theorem natural {χ : R} (e : S.τ (dualCodegree χ) = dualCodegree χ) :
    ∃ n : ℕ, dualCodegree χ = n ∧ 3 ≤ n := by
  have mem : dualCodegree χ ∈ K := ordinaryCodegree_conjugate_mem_dimensionField χ .refl
  obtain ⟨z,h⟩ := quadratic_fixed_integer S.pair mem (ordinaryCodegree_isDNumber χ).1 e
  have pos := one_lt_codegree S.rank χ
  rw [← h,Complex.intCast_re] at pos
  have l : 1 < z := by exact_mod_cast pos
  have neq : z ≠ 2 := by
    rintro rfl
    exact no_codegree_two S.rank S.perfect χ (by simpa using h.symm)
  refine ⟨z.toNat,?_,by omega⟩
  rw [← h]
  exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ z by omega)).symm

end Frame
end CatLib.RankFive.Quadratic
