/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticProfileDescent
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticFibonacciProduct

/-! # Fibonacci products from the older bounded census -/

@[expose] public section
namespace Papers.Rank4.QuadraticConductor
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open CatLib.RankFour.QuadraticConductor

/-- The final quadratic profile forces the Fibonacci product and gives a
spherical structure on the input category. -/
theorem fibonacci_product_of_profiles {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (rank : Fintype.card (SimpleClass C)=4)
    {c a b n h j m A B l : ℕ}
    (dim : (c,a,b,n)∈dimensionRows) (compNorm : m∣n) (compPos : 0<j ∧ 0<m)
    (mass : n*h=m*(n-a)) (compDisc : h^2=4*m+c*j^2) (gap : c^2*j^2<4*m^2)
    (fpNorm : l∣n) (fpTrace : A<l) (fpPos : 0<B) (fpDiv : c∣A) (fpDisc : A^2=4*l+c*B^2)
    (fp : fusionGlobalFPDim (C:=C) ℂ=upperRoot c A B)
    (order : upperRoot c a b < fusionGlobalFPDim (C:=C) ℂ) :
    Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  have diff : ¬(a=A ∧ b=B) := by
    rintro ⟨rfl,rfl⟩
    rw [fp] at order
    exact order.false
  have eq := unique_quadratic_profile dim compNorm compPos mass compDisc gap fpNorm fpTrace fpPos fpDiv fpDisc diff
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := eq
  apply fibonacci_product_of_quadratic_profile sd rank
  rw [fp]
  unfold upperRoot
  norm_num
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

/-- Section 3.4 from the two conductor estimates. Here E is the signed
dimension pair, F the ordinary Perron pair and G the complementary signed
pair. The remaining inputs are quadratic-integer coordinates, the two
induction norm divisibilities and the trace of the dimension ratio.
The proof computes the two global dimensions and identifies the based ring. -/
theorem fibonacci_product_of_conductor_estimates {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (rank : Fintype.card (SimpleClass C)=4)
    {c U V : ℕ} (disc : DiscriminantRange c) (E F G : ConjugatePair c)
    (signed : E.mass+G.mass=1) (ordinary : F.mass<1) (order : E.hi<F.hi)
    (minE : 1<E.lo) (parity : E.trace%2=(E.coeff*c)%2)
    (divE : c∣E.trace) (divF : c∣F.trace) (dn : E.norm∣E.trace^2)
    (gNorm : G.norm∣E.norm) (fNorm : F.norm∣E.norm) (gIrr : 0<G.coeff) (fIrr : 0<F.coeff)
    (ratioTrace : ∃ t : ℤ,E.hi/F.hi+E.lo/F.lo=(t:ℝ))
    (unit : (U:ℝ)=G.hi/G.lo+G.lo/G.hi) (trace : 3≤U) (unitIrr : 0<V)
    (pell : U^2=4+c*V^2) (short : ShortFunctional c U V)
    (both : 2*F.gap^2+E.gap^2+G.gap^2≤4/(c:ℝ))
    (onlySigned : E.gap^2+G.gap^2≤(c.gcd 4:ℕ)/(c:ℝ))
    (fp : fusionGlobalFPDim (C:=C) ℂ=F.hi) :
    E.hi=5 ∧ fusionGlobalFPDim (C:=C) ℂ=(15+5*Real.sqrt 5)/2 ∧
      Model.fibonacciSquared.Represents C ∧ AdmitsSphericalStructure C := by
  obtain ⟨_,dim,perron⟩ := profile_of_conductor_estimates disc E F G signed ordinary order minE parity
    divE divF dn gNorm fNorm gIrr fIrr ratioTrace unit trace unitIrr pell short both onlySigned
  have p := fp.trans perron
  refine ⟨dim,p,fibonacci_product_of_quadratic_profile sd rank ?_⟩
  rw [p]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

end Papers.Rank4.QuadraticConductor
