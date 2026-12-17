/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Quadratic.QuadraticEvidence
public import CatLib.Classification.RankThree.Quadratic.QuadraticDivisibility
public import CatLib.Classification.RankThree.Quadratic.QuadraticQuotient
public import CatLib.Classification.RankThree.Quadratic.QuadraticPurity

/-! # Spherical descent for the mixed quadratic branch of rank three -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open CategoryTheory CatLib CatLib.RankTwo SelfDualSphericalization IntermediateField Matrix
open scoped Matrix IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

private theorem conversion (P : Parameters) (v : Fin 3 → ℂ) :
    P.CharacterEquations v ↔ SignedCharacter P.k P.l P.m P.n v := by
  constructor <;> intro h <;> exact ⟨h.unit,by simpa using h.xx,by simpa using h.yy,by simpa using h.xy⟩

private theorem fp_coordinates (P : Parameters)
    (ht : categoryTable ℂ e=selfDualTable P.k P.l P.m P.n) :
    let v (i : Fin 3) := (P.dimension i:ℂ)
    P.CharacterEquations v ∧ v ⬝ᵥ v=(fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  let v (i : Fin 3) := (P.dimension i : ℂ)
  have u : v 0=1 := by
    have t := P.dimension_character.map_mul 0 0
    simp [selfDualTable, Fin.sum_univ_three] at t
    dsimp only [v]
    exact_mod_cast (mul_eq_left₀ (P.dimension_character.positive 0).ne').mp t
  obtain ⟨χ,hχ⟩ := ModularDimension.exists_character e P.dimension (ht ▸ P.dimension_character)
  have pos (i : SimpleClass C) : 0 < χ (GrothendieckRing.of i.rep) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hχ]; exact P.dimension_character.positive _
  refine ⟨?_,?_⟩
  · obtain ⟨xx,yy,xy,_⟩ := P.dimension_equations
    exact ⟨u,by exact_mod_cast xx,by exact_mod_cast yy,by exact_mod_cast xy⟩
  · rw [ModularDimension.globalFPDim_of_character χ pos,←e.sum_comp]
    simp [dotProduct,←pow_two,hχ]

private theorem square_mod_four {a b : ℤ} (h : a ≡ b [ZMOD 2]) : a^2 ≡ b^2 [ZMOD 4] := by
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨d*(d+a),?_⟩
  have eq : b=a+2*d := by omega
  rw [eq]; ring

private theorem real_eq {x y : ℂ} (xr : x.im=0) (yr : y.im=0) (eq : x.re=y.re) : x=y :=
  Complex.ext eq (xr.trans yr.symm)

private theorem ratio_re {x y : ℂ} (xr : x.im=0) (yr : y.im=0) :
    (x/y).re=x.re/y.re := by
  have ex : (x.re:ℂ)=x := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr xr)
  have ey : (y.re:ℂ)=y := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr yr)
  exact congrArg Complex.re ((Complex.ofReal_div _ _).trans (congrArg₂ (·/·) ex ey)).symm

include hu in
/-- Every nonintegral complex categorification of a reducible rank-three
table with positive mixed coefficients has a spherical pivot. This is the
mixed quadratic case of Ostrik's Theorem 5.1. -/
theorem quadratic_mixed_spherical (P : Parameters) (red : ¬ P.IsCubic)
    (ht : categoryTable ℂ e=selfDualTable P.k P.l P.m P.n)
    (irr : ¬ ∃ q : ℚ, (q:ℂ)=(fusionGlobalFPDim (C := C) ℂ:ℂ))
    (hk : 0<P.k) (hl : 0<P.l) : AdmitsSphericalStructure C := by
  classical
  let sd := selfDualSimples_of_table e hu ht
  let c := fun i j l => signedCoefficient sd (e i) (e j) (e l)
  let s := liftDimension sd e
  let u (i : Fin 3) := (P.dimension i : ℂ)
  let D := (fusionGlobalFPDim (C := C) ℂ:ℂ)
  let d := s ⬝ᵥ s
  let L := adjoin ℚ (Set.range s)
  obtain ⟨same,degree⟩ := quadratic_liftDimensionField sd e hu P red ht irr
  change Module.finrank ℚ L=2 at degree
  change L=ℚ⟮D⟯ at same
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by rw [degree];decide)
  have Dmem : D ∈ L := by rw [same];exact mem_adjoin_simple_self ℚ D
  obtain ⟨τ,move,pair⟩ := quadratic_embedding_pair L degree Dmem irr
  have vals (i : Fin 3) : s i ∈ L := subset_adjoin _ _ ⟨i,rfl⟩
  have dmem : d ∈ L := L.sum_mem fun i _ => L.mul_mem (vals i) (vals i)
  have umem (i : Fin 3) : u i ∈ L := by rw [show L=ℚ⟮D⟯ from same]; exact quadratic_fp_coordinates e P red ht irr i
  obtain ⟨uc,ue⟩ := fp_coordinates e P ht
  change u ⬝ᵥ u=D at ue
  have uc' : SignedCharacter P.k P.l P.m P.n u := (conversion P u).mp uc
  have sc : SignedCharacter (c 1 1 2) (c 2 2 1) (c 1 1 1) (c 2 2 2) s := canonicalSignedCharacter sd e hu
  have au : (P.k:ℤ)^2+(P.l:ℤ)^2=(P.k:ℤ)*P.n+(P.l:ℤ)*P.m+1 := by exact_mod_cast P.assoc
  have as_ := sc.associativity (show s 2 ≠ 0 from FusionCenter.simple_quantumDimension_ne_zero ℂ (lift sd (e 2).rep).1)
  have mapdot (v : Fin 3 → ℂ) : (τ∘v) ⬝ᵥ (τ∘v) = τ (v ⬝ᵥ v) := by simp [dotProduct]
  have us : τ∘u ≠ u := by
    intro h
    apply move
    rw [←show u ⬝ᵥ u=D from ue,←mapdot,h]
  have ss : τ∘s ≠ s := by
    intro h
    have eq : τ.toRatAlgEquiv.toAlgHom.comp L.val=L.val := by
      apply adjoin_algHom_ext ℚ
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
    exact move (DFunLike.congr_fun eq (⟨D,Dmem⟩ : L))
  have pu : 0<D.re ∧ D.im=0 := ue ▸ uc'.positive_codegree
  have pu' : 0<(τ D).re ∧ (τ D).im=0 := by rw [←show u ⬝ᵥ u=D from ue,←mapdot];exact (uc'.map_ring τ).positive_codegree
  have ps : 0<d.re ∧ d.im=0 := sc.positive_codegree
  have ps' : 0<(τ d).re ∧ (τ d).im=0 := by rw [show τ d=(τ∘s) ⬝ᵥ (τ∘s) from (mapdot s).symm];exact (sc.map_ring τ).positive_codegree
  obtain ⟨A,Ax,Ay,Ab,As,x,y,Ag,Ar⟩ := uc'.codegree_pair au τ us L umem pair D ue.symm pu pu'
  obtain ⟨B,Bx,By,Bb,Bs,_,_,_,_⟩ := sc.codegree_pair as_ τ ss L vals pair d rfl ps ps'
  have ub : A.a+A.g=P.b := As
  let sb : ℤ := 7+3*(c 1 1 2)^2+3*(c 2 2 1)^2+(c 1 1 1)^2+(c 2 2 2)^2
  have sbEq : B.a+B.g=sb := Bs
  have bound (i j t : Fin 3) :
      |c i j t| ≤ (selfDualTable P.k P.l P.m P.n i j t : ℤ) ∧
      c i j t ≡ (selfDualTable P.k P.l P.m P.n i j t : ℤ) [ZMOD 2] := by
    rw [←ht]; exact signedCoefficient_bounds sd _ _ _
  have bound' {a : ℤ} {n : ℕ} (h : |a|≤(n:ℤ)) : a^2 ≤ (n:ℤ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg a) h 2
  have compare : sb ≤ P.b := by
    have x : (c 1 1 2)^2 ≤ (P.k:ℤ)^2 := bound' (bound 1 1 2).1
    have y : (c 2 2 1)^2 ≤ (P.l:ℤ)^2 := bound' (bound 2 2 1).1
    have z : (c 1 1 1)^2 ≤ (P.m:ℤ)^2 := bound' (bound 1 1 1).1
    have w : (c 2 2 2)^2 ≤ (P.n:ℤ)^2 := bound' (bound 2 2 2).1
    change 7+3*(c 1 1 2)^2+3*(c 2 2 1)^2+(c 1 1 1)^2+(c 2 2 2)^2 ≤
      7+3*(P.k:ℤ)^2+3*(P.l:ℤ)^2+(P.m:ℤ)^2+(P.n:ℤ)^2
    linarith only [x,y,z,w]
  apply spherical_of_signed_trace_eq sd e hu P ht hk hl
  change sb=P.b
  by_contra! bad
  have dec : B.a+B.g<A.a+A.g := by rw [ub,sbEq];omega
  have parity : (A.a+A.g)%4=(B.a+B.g)%4 := by
    rw [ub,sbEq]
    have a := square_mod_four ((bound 1 1 2).2 : c 1 1 2≡(P.k:ℤ) [ZMOD 2])
    have b := square_mod_four ((bound 2 2 1).2 : c 2 2 1≡(P.l:ℤ) [ZMOD 2])
    have m := square_mod_four ((bound 1 1 1).2 : c 1 1 1≡(P.m:ℤ) [ZMOD 2])
    have n := square_mod_four ((bound 2 2 2).2 : c 2 2 2≡(P.n:ℤ) [ZMOD 2])
    exact (show sb ≡ P.b [ZMOD 4] from (((((Int.ModEq.refl (7:ℤ)).add (a.mul_left 3)).add (b.mul_left 3)).add m).add n)).symm
  have rvec : ![1,(x:ℂ),(y:ℂ)] ⬝ᵥ ![1,(x:ℂ),(y:ℂ)] = (A.g:ℂ) := by rw [Ag];simp [dotProduct,Fin.sum_univ_three,pow_two]
  have gn : (A.g:ℂ) ≠ 0 := by exact_mod_cast (show A.g ≠ 0 by linarith only [A.unit_bound])
  have nzX : D≠0 := fun h => by simp [h] at pu
  have nzY : d≠0 := fun h => by change 0<d.re ∧ _ at ps;simp [h] at ps
  have fx : IsIntegral ℤ (d/D) := ue ▸ signed_quotient_of_unsigned_character sd e hu P ht u uc (ue.symm ▸ nzX)
  have fg : IsIntegral ℤ (d/A.g) := rvec ▸ signed_quotient_of_unsigned_character sd e hu P ht _ ((conversion P _).mpr Ar) (rvec.symm ▸ gn)
  have fs : IsIntegral ℤ (d/τ d) := signed_quotient_of_signed_conjugate sd e τ
  obtain ⟨div,divg,ratio⟩ := quadratic_divisibilities L τ pair Dmem dmem nzX nzY A.b B.b A.g
    (by linarith only [A.unit_bound]) Ab Bb fx fg fs
  by_cases repeatEq : B.x=B.y
  · apply B.repeated_impossible repeatEq (Bs ▸ signed_trace_gt_nine as_) A.g _ x y Ag divg
    rw [Ag]; exact integer_codegree_gt_two (by exact_mod_cast hk.ne') (by exact_mod_cast hl.ne') Ar
  · have distinct : A.x≠A.y := fun h => move (real_eq pu'.2 pu.2 (Ay.symm.trans (h.symm.trans Ax)))
    apply A.impossible B distinct repeatEq dec parity x y Ag div divg
    intro eq
    obtain ⟨T,T',S,t,t',q⟩ := ratio eq
    rw [Ax,Ay,Bx,By]
    refine ⟨T,T',S,?_,?_,?_⟩
    · simpa [ratio_re pu.2 ps.2,ratio_re pu'.2 ps'.2] using congrArg Complex.re t
    · simpa [ratio_re pu.2 ps'.2,ratio_re pu'.2 ps.2] using congrArg Complex.re t'
    · simpa [ratio_re ps.2 ps'.2,ratio_re ps'.2 ps.2] using congrArg Complex.re q

end CatLib.RankThree
