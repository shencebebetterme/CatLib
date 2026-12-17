/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 00:15:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FortyTwoExclusion
public import CatLib.NumberTheory.FixedIntegers

/-! # The self-dual fixed-action edge with a rank-three subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FixedEdge
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter CharacterProjector SelfDualSphericalization
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) {m : ℕ}
    (ht : categoryTable ℂ e=fixedInvolutionTable 1 0 2 m)

include hu ht in
/-- Every spherical dimension row on this edge is (1,1,2,s), where s is a
root of the quadratic dimension equation. -/
theorem pivotal_row (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ s : ℝ,s^2=6+(m:ℝ)*s ∧ ∀ i,pivotalDimension ℂ p (e i).rep= ![1,1,2,(s:ℂ)] i := by
  let w (i : Fin 4) := pivotalDimension ℂ p (e i).rep
  have unit : w 0=1 := by dsimp [w];rw [hu];exact
    (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have mul (i j : Fin 4) : w i*w j=∑ l,(categoryTable ℂ e i j l:ℂ)*w l := by
    dsimp only [w]
    simp only [←pivotalCharacter_of,←map_mul,categoryTable_grothendieck_mul ℂ e]
    simp [zsmul_eq_mul]
  have nz : w 3≠0 := simple_quantumDimension_ne_zero (X:=(e 3).rep) ℂ (p.iso.app (e 3).rep)
  have gx := mul 1 3
  have xy := mul 2 3
  have yy := mul 3 3
  simp [ht,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,unit] at gx xy yy
  have g : w 1=1 := mul_right_cancel₀ nz (by simpa using gx)
  have x : w 2=2 := xy.resolve_right nz
  have re : ((w 3).re:ℂ)=w 3 := Complex.conj_eq_iff_re.mp (sphericalDimension_real p hs _)
  refine ⟨(w 3).re,?_,?_⟩
  · apply Complex.ofReal_injective
    push_cast
    rw [re]
    rw [g,x] at yy
    linear_combination yy
  · change ∀ i,w i=_
    intro i
    fin_cases i <;> first | exact unit | exact g | exact x | exact re.symm

structure PositiveConjugate (s : ℝ) where
  y : ℝ
  pos : 0<y
  σ : ℂ ≃ₐ[ℚ] ℂ
  value : σ (s:ℂ)=(y:ℂ)
  τ : ℂ ≃ₐ[ℚ] ℂ
  move : τ (y:ℂ)≠(y:ℂ)

/-- An irrational root of the dimension equation has a positive conjugate.
Its two rational coordinates separate by applying a moving automorphism. -/
theorem positive_conjugate {s : ℝ} (sq : s^2=6+(m:ℝ)*s) (τ : ℂ ≃ₐ[ℚ] ℂ)
    (move : τ (s:ℂ)≠(s:ℂ)) : Nonempty (PositiveConjugate s) := by
  by_cases pos : 0<s
  · exact ⟨⟨s,pos,AlgEquiv.refl,rfl,τ,move⟩⟩
  have cs : (s:ℂ)^2=6+(m:ℂ)*(s:ℂ) := by exact_mod_cast sq
  have ts : τ (s:ℂ)^2=6+(m:ℂ)*τ (s:ℂ) := by simpa [map_ofNat] using congrArg τ cs
  have conj : τ (s:ℂ)=(m:ℂ)-(s:ℂ) := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (τ (s:ℂ)-(s:ℂ))*(τ (s:ℂ)-((m:ℂ)-(s:ℂ)))=0 by
      linear_combination ts-cs)).resolve_left (sub_ne_zero.mpr move)
  let y : ℝ := m-s
  have pv : 0<y := by
    have sn : s≠0 := by rintro rfl;norm_num at sq
    dsimp [y];linarith [Nat.cast_nonneg (α:=ℝ) m,lt_of_le_of_ne (le_of_not_gt pos) sn]
  have yv : τ (s:ℂ)=(y:ℂ) := by simpa [y] using conj
  exact ⟨⟨y,pv,τ,yv,τ,fun h => move (τ.injective (by simpa only [yv] using h))⟩⟩

theorem PositiveConjugate.compare {s : ℝ} (E : PositiveConjugate s) {a b c f : ℤ}
    (eq : (a:ℝ)+b*E.y=c+f*E.y) : a=c ∧ b=f := by
  have eqc : (a:ℂ)+b*(E.y:ℂ)=c+f*(E.y:ℂ) := by exact_mod_cast eq
  have mapped : (a:ℂ)+b*E.τ (E.y:ℂ)=c+f*E.τ (E.y:ℂ) := by simpa using congrArg E.τ eqc
  have same : (b:ℂ)=f := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show ((b:ℂ)-f)*(E.τ (E.y:ℂ)-(E.y:ℂ))=0 by
      linear_combination mapped-eqc)).resolve_right (sub_ne_zero.mpr E.move)
  obtain rfl : b=f := by exact_mod_cast same
  exact ⟨by exact_mod_cast add_right_cancel eq,rfl⟩

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

include hu ht in
/-- The characters (1,−1,0,0) and (1,1,−1,0) force distinct constituents
with dimensions G/2 and G/3. -/
theorem central_pair (sd : SelfDualSimples C) (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ B : Bool ↪ ↥(inducedUnitSupport (C:=C)),∀ t,
      pivotalDimension ℂ p (B t).1.rep.1=(∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)/(if t then 3 else 2) := by
  let v : Bool → Fin 4 → ℂ := fun t => if t then ![1,1,-1,0] else ![1,-1,0,0]
  have hχ (t) : ∃ χ : GrothendieckRing C →+* ℂ,∀ i,χ (GrothendieckRing.of (e i).rep)=v t i := by
    apply ModularDimension.character_of_table e (v t)
    · rw [←hu,e.symm_apply_apply];cases t <;> norm_num [v,Matrix.cons_val]
    · intro i j
      rw [ht]
      cases t <;> fin_cases i <;> fin_cases j <;>
        norm_num [v,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val]
  choose χ hχ using hχ
  have inj : Function.Injective χ := by
    intro a b he
    have h := DFunLike.congr_fun he (GrothendieckRing.of (e 1).rep)
    cases a <;> cases b <;> norm_num [hχ,v,Matrix.cons_val] at *
  have cd t : codegree (χ t)=if t then 3 else 2 := by
    rw [codegree,←e.sum_comp];cases t <;> norm_num [Fin.sum_univ_four,hχ,v,Matrix.cons_val]
  obtain ⟨B,hB⟩ := InducedUnit.constituents_of_selfDual_characters p hs sd χ inj
  exact ⟨B,fun t => (hB t).trans (by rw [cd])⟩

end CatLib.RankFour.FixedEdge
