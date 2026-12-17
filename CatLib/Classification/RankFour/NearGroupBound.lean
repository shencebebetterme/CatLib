/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:58:06 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.NearGroupAtoms
public import CatLib.Classification.RankFour.NearGroupIndicators
public import CatLib.Classification.RankFour.NearGroupThreeDNumber
public import CatLib.Classification.RankFour.NearGroupGaloisAverage

/-! # The four possible C₃ near-group parameters -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

private theorem two_rows {d q t E H a v : ℂ} (sum : d+q=t) (prod : d*q= -3)
    (dE : E=6+t*d) (qH : H=6+t*q) (pos : E≠0) (pos' : H≠0) :
    (a+d*v)/E + (a+q*v)/H=a/3 := by
  have add : 3*(E+H)=E*H := by
    rw [dE,qH]
    linear_combination -3*t*(sum)-t^2*prod
  have cross : d*H+q*E=0 := by
    rw [dE,qH]
    linear_combination 6*sum+2*t*prod
  field_simp [pos,pos']
  linear_combination a*add+3*v*cross

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (e i)=e (pairDual i))

include hu dual in
/-- For any spherical categorification of the C₃ near-group rule, the
noninvertible coefficient is exactly one of 0, 2, 3, 6. -/
theorem nearGroup_parameter (m : ℕ) (tab : categoryTable ℂ e=nearGroupC3 m)
    (p : PivotalStructure C) (hs : p.IsSpherical) : m=0 ∨ m=2 ∨ m=3 ∨ m=6 := by
  classical
  rcases nearGroup_three_dvd e m tab with two | ⟨k,rfl⟩
  · exact Or.inr (Or.inl two)
  suffices 3*k≤6 by omega
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let r := ribbonCenterOfSpherical ℂ p hs
  let w := centerWeight p
  let z := twistScalar ℂ r
  let E := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
  have ht := centerBraidingTwist_induced p
  have nE : E≠0 := sphericalGlobalDimension_ne_zero p hs
  obtain ⟨d,sq,row⟩ := nearGroup_pivotal_row e hu tab p
  let t := ((3*k:ℕ):ℂ)
  change d^2=t*d+3 at sq
  have value : E=6+t*d := by
    dsimp only [E]
    rw [←e.sum_comp]
    simp only [row,Fin.sum_univ_four]
    change 1^2+d^2+1^2+1^2=_
    linear_combination sq
  obtain ⟨mass,pos,_⟩ := centerMeasure_properties p hs
  refine nearGroup_six_of_paired_moments (3*k) w z ?_ ?_ mass pos (nearGroup_forced_atom e hu tab p hs dual) ?_
  · intro b
    let A := algebraicClosure ℚ ℂ
    have alg (Y : C) : pivotalDimension ℂ p Y∈A :=
      mem_algebraicClosure_iff'.mpr ((pivotalDimension_isIntegral ℂ p Y).tower_top (A:=ℚ))
    exact mem_algebraicClosure_iff'.mp (A.toSubalgebra.pow_mem
      (A.div_mem (alg b.rep.1) (A.sum_mem (fun i _ => A.toSubalgebra.pow_mem (alg i.rep) 2))) 2)
  · exact fun b => twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b)
  intro n hn hi
  obtain ⟨τ,flip,fix⟩ := nearGroup_conjugation k n hn hi sq
  refine ⟨τ,fun γ => ?_⟩
  let ν (i : Fin 4) := RankThree.inductionTwistTrace r (e i) n/E
  have fixed (i : Fin 4) : τ (ν i)=ν i := fix _ (normalized_inductionTwist_mem p hs r ht _ n)
  have unit : ν 0=1 := by dsimp [ν]; rw [hu,RankThree.inductionTwistTrace_unit p hs r ht,div_self nE]
  let a := 1+ν 2+ν 3
  let x := ∑ b,w b*z b^n
  have moment : x=(a+d*ν 1)/E := by
    have gs := RankThree.center_gaussSum_pow p r ht n
    simp_rw [centerDimension_eq_pivotalDimension p r ht] at gs
    have calc0 : x=(∑ i : SimpleClass C,pivotalDimension ℂ p i.rep * (RankThree.inductionTwistTrace r i n/E))/E := by
      dsimp only [x,w,z,centerWeight]
      simp only [div_pow,div_mul_eq_mul_div,←Finset.sum_div,gs]
      simp only [←mul_div_assoc,←Finset.sum_div,div_div,←pow_two]
      rfl
    rw [calc0,←e.sum_comp]
    change (∑ i : Fin 4,pivotalDimension ℂ p (e i).rep*ν i)/E=_
    simp only [row,Fin.sum_univ_four,unit]
    change (1*1+d*ν 1+1*ν 2+1*ν 3)/E=(a+d*ν 1)/E
    dsimp only [a]; ring
  have q : τ d=t-d := flip
  have τt : τ t=t := map_natCast τ _
  have τa : τ a=a := by simp only [a,map_add,map_one,fixed]
  have H : τ E=6+t*τ d := by rw [value,map_add,map_ofNat,map_mul,τt]
  have pair : x+τ x=a/3 := by
    rw [moment,map_div₀,map_add,map_mul,τa,fixed]
    apply two_rows (d:=d) (q:=τ d) (t:=t) (by rw [q]; ring)
      (by rw [q]; linear_combination -sq) value H nE ((_root_.map_ne_zero τ).mpr nE)
  change (γ (x+τ x)).re≤_
  rw [pair,map_div₀,map_ofNat,Complex.div_ofNat_re]
  simp only [a,map_add,map_one,Complex.add_re,Complex.one_re]
  have bound (j : Fin 4) (h : j=2 ∨ j=3) : (γ (ν j)).re ≤ if 3∣n then 1 else 0 :=
    (Complex.re_le_norm _).trans (nearGroup_group_indicator e hu tab p hs dual j h n hn γ)
  have g := bound 2 (Or.inl rfl)
  have gg := bound 3 (Or.inr rfl)
  split_ifs at g gg ⊢ <;> linarith

end CatLib.RankFour
