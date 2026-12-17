/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:11:52 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.Classification.RankTwo.Obstructions
public import CatLib.FusionCategory.Sphericalization.SignedDimensionData

/-! # Spherical descent when an invertible simple exchanges the other two simples -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- Purity of a tensor square with two summand types of the same absolute
signed dimension. The arithmetic is the rank-two ENO dimension quotient. -/
private theorem square_purity (a b m n : ℤ) (d t : ℝ) (da : |a| ≤ m) (db : |b| ≤ n)
    (pa : a ≡ m [ZMOD 2]) (pb : b ≡ n [ZMOD 2])
    (hd : d^2 = 1+((a:ℝ)+b)*d) (ht : t^2 = 1+((m:ℝ)+n)*t)
    (hi : IsIntegral ℤ ((((1+d^2)/(1+t^2)):ℝ):ℂ)) : a^2=m^2 ∧ b^2=n^2 := by
  let p := ((m+n+a+b)/2).toNat
  let q := ((m+n-a-b)/2).toNat
  rw [abs_le] at da db
  change a % 2 = m % 2 at pa
  change b % 2 = n % 2 at pb
  have sum : (p:ℤ)+q = m+n := by dsimp [p,q]; omega
  have dif : (p:ℤ)-q = a+b := by dsimp [p,q]; omega
  have h := RankTwo.lift_purity p q (d:ℂ) (t:ℂ) (by
    have h : (p:ℝ)-q = (a:ℝ)+b := by exact_mod_cast dif
    exact_mod_cast (show d^2=1+((p:ℝ)-q)*d by rwa [h])) (by
    have h : (p:ℝ)+q = (m:ℝ)+n := by exact_mod_cast sum
    exact_mod_cast (show t^2=1+((p:ℝ)+q)*t by rwa [h])) (by exact_mod_cast hi)
  rcases h with h | h
  · have ha : a = -m := by omega
    have hb : b = -n := by omega
    simp [ha,hb]
  · have ha : a=m := by omega
    have hb : b=n := by omega
    simp [ha,hb]

private theorem square_purity_signed (a b m n : ℤ) (x y d : ℝ) (bounds : |a| ≤ m ∧ |b| ≤ n)
    (par : a ≡ m [ZMOD 2] ∧ b ≡ n [ZMOD 2]) (xy : y=x ∨ y= -x)
    (hx : x^2=1+(a:ℝ)*x+(b:ℝ)*y) (hd : d^2=1+((m:ℝ)+n)*d)
    (quot : IsIntegral ℤ ((((1+x^2)/(1+d^2)):ℝ):ℂ)) : a^2=m^2 ∧ b^2=n^2 := by
  rcases xy with same | opp
  · exact square_purity a b m n x d bounds.1 bounds.2 par.1 par.2 (by rw [same] at hx; linarith) hd quot
  · have bpar : -b ≡ n [ZMOD 2] := by
      have h := par.2
      change b % 2 = n % 2 at h
      change (-b) % 2 = n % 2
      omega
    have h := square_purity a (-b) m n x d bounds.1 (by simpa using bounds.2) par.1 bpar
      (by rw [opp] at hx; push_cast; linarith) hd quot
    simpa using h

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The permutation of the simple labels for an invertible simple acting freely. -/
def freeAction : Fin 4 → Fin 4 := ![1,0,3,2]

set_option maxHeartbeats 1200000 in
/-- In a self-dual category, a nontrivial invertible simple acting freely forces
a spherical structure. The row is the permutation on all four actual simples. -/
theorem spherical_of_free_invertible_action (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ)
    (row : ∀ i j, categoryTable ℂ e 1 i j = if j = freeAction i then 1 else 0) :
    AdmitsSphericalStructure C := by
  classical
  let U := Parameters.read (ordinaryTensor e)
  let S := Parameters.read (signedTensor sd e)
  have u := read_ordinaryTensor sd e hu
  have s := read_signedTensor sd e hu
  change U.tensor = ordinaryTensor e at u
  change S.tensor = signedTensor sd e at s
  have pairs (i j k : Fin 4) : |S.tensor i j k| ≤ U.tensor i j k ∧
      S.tensor i j k ≡ U.tensor i j k [ZMOD 2] := by
    rw [u,s]
    exact signedCoefficient_bounds sd (e i) (e j) (e k)
  have urow (i j : Fin 4) : U.tensor 1 i j = if j=freeAction i then 1 else 0 := by
    rw [u]
    change (categoryTable ℂ e 1 i j : ℤ) = _
    rw [row]; split <;> rfl
  have ua : U.a=0 := urow 1 1
  have ub : U.b=0 := urow 1 2
  have uc : U.c=0 := urow 1 3
  have ud : U.d=0 := urow 2 2
  have ue : U.e=1 := urow 2 3
  have uf : U.f=0 := urow 3 3
  have zero {a : ℤ} (h : |a| ≤ 0) : a=0 := by simpa using h
  have sa : S.a=0 := zero ((show |S.a| ≤ U.a from (pairs 1 1 1).1).trans_eq ua)
  have sb : S.b=0 := zero ((show |S.b| ≤ U.b from (pairs 1 1 2).1).trans_eq ub)
  have sc : S.c=0 := zero ((show |S.c| ≤ U.c from (pairs 1 1 3).1).trans_eq uc)
  have ss : S.d=0 := zero ((show |S.d| ≤ U.d from (pairs 1 2 2).1).trans_eq ud)
  have sf : S.f=0 := zero ((show |S.f| ≤ U.f from (pairs 1 3 3).1).trans_eq uf)
  have se : S.e=1 ∨ S.e= -1 := by
    obtain ⟨a,b⟩ := pairs 1 2 3
    change |S.e| ≤ U.e at a
    change S.e % 2 = U.e % 2 at b
    rw [ue,abs_le] at a
    rw [ue] at b
    omega
  let H := dimensionCharacters sd
  let A i := H.signed (e i)
  let D i := H.ordinary (e i)
  have a0 : A 0=1 := by simpa [A,hu] using H.signed_unit
  have d0 : D 0=1 := by simpa [D,hu] using H.ordinary_unit
  have am (i j : Fin 4) : A i*A j = ∑ k, (S.tensor i j k : ℝ)*A k := by
    rw [s]
    exact (H.signed_product (e i) (e j)).trans (e.sum_comp _).symm
  have dm (i j : Fin 4) : D i*D j = ∑ k, (U.tensor i j k : ℝ)*D k := by
    rw [u]
    simpa [D,ordinaryTensor,categoryTable] using ((H.ordinary_product (e i) (e j)).trans (e.sum_comp _).symm)
  have ag := am 1 1
  have ax := am 1 2
  have axx := am 2 2
  have ayy := am 3 3
  have dg := dm 1 1
  have dx := dm 1 2
  have dxx := dm 2 2
  have dyy := dm 3 3
  simp [Parameters.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,a0,sa,sb,sc,ss,sf] at ag ax axx ayy
  simp [Parameters.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,d0,ua,ub,uc,ud,ue,uf] at dg dx dxx dyy
  have dg1 : D 1=1 := by nlinarith [H.positive (e 1),show 0<D 1 from H.positive (e 1)]
  have same : D 3=D 2 := by simpa [dg1] using dx.symm
  have ar : A 1=1 ∨ A 1= -1 := sq_eq_one_iff.mp (by nlinarith : A 1^2=1)
  have asign : A 3=A 2 ∨ A 3= -A 2 := by
    rcases ar with h | h <;> rcases se with t | t <;> simp [h,t] at ax <;> grind
  have asq : A 3^2=A 2^2 := by rcases asign with h | h <;> simp [h]
  have quotient : IsIntegral ℤ ((((1+(A 2)^2)/(1+(D 2)^2)):ℝ):ℂ) := by
    have q := H.quotient
    rw [← e.sum_comp (fun i => H.signed i^2),← e.sum_comp (fun i => H.ordinary i^2)] at q
    change IsIntegral ℤ (((((∑ i : Fin 4, A i^2)/(∑ i : Fin 4, D i^2)):ℝ)):ℂ) at q
    have e' : ((∑ i : Fin 4, A i^2)/(∑ i : Fin 4, D i^2)) = (1+(A 2)^2)/(1+(D 2)^2) := by
      rw [Fin.sum_univ_four,Fin.sum_univ_four,a0,d0,dg1,asq,same,show A 1^2=1 by nlinarith]
      field_simp
      ring
    rwa [e'] at q
  obtain ⟨pg,ph⟩ := square_purity_signed S.g S.h U.g U.h (A 2) (A 3) (D 2)
    ⟨(pairs 2 2 2).1,(pairs 2 2 3).1⟩ ⟨(pairs 2 2 2).2,(pairs 2 2 3).2⟩ asign
    (by nlinarith) (by rw [same] at dxx; nlinarith) quotient
  obtain ⟨pi,pj⟩ := square_purity_signed S.i S.j U.i U.j (A 2) (A 3) (D 2)
    ⟨(pairs 3 3 2).1,(pairs 3 3 3).1⟩ ⟨(pairs 3 3 2).2,(pairs 3 3 3).2⟩ asign
    (by nlinarith) (by rw [same] at dyy; nlinarith) quotient
  apply spherical_of_equal_casimir_trace sd e e hu
  rw [← s,← u,casimirTrace_eq_sum,casimirTrace_eq_sum]
  simp [Fin.sum_univ_four,Parameters.tensor,selfDualTable,Matrix.cons_val,sa,sb,sc,ss,sf,ua,ub,uc,ud,ue,uf,
    pg,ph,pi,pj,show S.e^2=1 from sq_eq_one_iff.mpr se]

/-- The free-action branch of Theorem 5.1 stated directly in the category.
Only the product of the invertible simple with one of the two remaining
simples is needed; rigidity determines the other three products. -/
theorem spherical_of_invertible_swapping (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep)
    (swap : Nonempty ((e 1).rep ⊗ (e 2).rep ≅ (e 3).rep)) : AdmitsSphericalStructure C := by
  apply spherical_of_free_invertible_action sd e hu
  obtain ⟨xy⟩ := swap
  let G := (e 1).rep
  let X := (e 2).rep
  let Y := (e 3).rep
  let unit : (e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso ℂ
  let := (inv.pairing_isIso (Gᘁ : C)).2
  let gg : G ⊗ G ≅ 𝟙_ C := whiskerLeftIso G (sd (e 1)).some ≪≫ (asIso (η_ G (Gᘁ : C))).symm
  have action (i : Fin 4) : Nonempty (G ⊗ (e i).rep ≅ (e (freeAction i)).rep) := by
    fin_cases i
    · exact ⟨whiskerLeftIso G unit ≪≫ ρ_ G⟩
    · exact ⟨gg ≪≫ unit.symm⟩
    · exact ⟨xy⟩
    · exact ⟨whiskerLeftIso G xy.symm ≪≫ (α_ G G X).symm ≪≫ whiskerRightIso gg X ≪≫ λ_ X⟩
  intro i j
  obtain ⟨v⟩ := action i
  change Module.finrank ℂ ((e j).rep ⟶ G ⊗ (e i).rep) = _
  rw [(Linear.homCongr ℂ (Iso.refl _) v).finrank_eq,simpleClass_hom_finrank]
  simp


/-- A nonunit tensor-invertible simple which moves either of the two other
simple classes gives a spherical structure, independently of any numbering. -/
theorem spherical_of_moved_simple (sd : SelfDualSimples C) (hr : Fintype.card (SimpleClass C) = 4)
    (g x : SimpleClass C) (inv : IsTensorInvertible g.rep) (gu : g ≠ fusionUnitClass ℂ)
    (xu : x ≠ fusionUnitClass ℂ) (xg : x ≠ g) (moved : ¬ Nonempty (g.rep ⊗ x.rep ≅ x.rep)) :
    AdmitsSphericalStructure C := by
  classical
  let F := tensorLeft g.rep
  let : F.IsEquivalence := inv.isEquivalence_tensorLeft
  let T := g.rep ⊗ x.rep
  let : Simple T := simple_obj F x.rep
  let y := SimpleClass.of T
  let u := fusionUnitClass (C := C) ℂ
  let eY : T ≅ y.rep := (SimpleClass.repOfIso T).symm
  let unit : u.rep ≅ 𝟙_ C := fusionUnitClassRepIso ℂ
  let := (inv.pairing_isIso (g.repᘁ : C)).2
  let gg : g.rep ⊗ g.rep ≅ 𝟙_ C :=
    whiskerLeftIso g.rep (sd g).some ≪≫ (asIso (η_ g.rep (g.repᘁ : C))).symm
  have eq_of_iso {i j : SimpleClass C} (e : i.rep ≅ j.rep) : i=j := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩
  have yu : y ≠ u := fun h => xg (eq_of_iso (F.preimageIso (eY ≪≫ eqToIso (congrArg SimpleClass.rep h)
    ≪≫ unit ≪≫ gg.symm)))
  have yg : y ≠ g := fun h => xu (eq_of_iso (F.preimageIso (eY ≪≫ eqToIso (congrArg SimpleClass.rep h)
    ≪≫ (ρ_ g.rep).symm ≪≫ whiskerLeftIso g.rep unit.symm)))
  have yx : y ≠ x := fun h => moved ⟨eY ≪≫ eqToIso (congrArg SimpleClass.rep h)⟩
  let num : Fin 4 → SimpleClass C := ![u,g,x,y]
  have inj : Function.Injective num := by
    intro i j
    change g ≠ u at gu
    change x ≠ u at xu
    fin_cases i <;> fin_cases j <;> simp [num,Matrix.cons_val,gu,xu,xg,yu,yg,yx,
      Ne.symm gu,Ne.symm xu,Ne.symm xg,Ne.symm yu,Ne.symm yg,Ne.symm yx]
  let e := Equiv.ofBijective num ((Fintype.bijective_iff_injective_and_card num).mpr ⟨inj,by simp [hr]⟩)
  exact spherical_of_invertible_swapping sd e rfl inv ⟨eY⟩


end CatLib.RankFour

