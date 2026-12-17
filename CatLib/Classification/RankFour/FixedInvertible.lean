/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:19:48 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FreeInvertible
public import CatLib.FusionCategory.Sphericalization.SignedCharacters

/-! # The two rational characters for a fixed invertible simple -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
open scoped CatLib.SelfDualSphericalization.Cover

/-- The action of an order-two invertible simple fixing both noninvertible classes. -/
def fixedAction : Fin 4 → Fin 4 := ![1,0,2,3]

/-- The signed stabilizers of both other simple classes are the same sign, and
this sign is the canonical dimension of the invertible lift. -/
theorem fixed_signed_normal_form (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ)
    (row : ∀ i j, categoryTable ℂ e 1 i j = if j = fixedAction i then 1 else 0) :
    let p := Parameters.read (signedTensor sd e)
    ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ (dimensionCharacters sd).signed (e 1) = (r : ℝ) ∧
      p.a=0 ∧ p.b=0 ∧ p.c=0 ∧ p.d=r ∧ p.e=0 ∧ p.f=r := by
  classical
  let p := Parameters.read (signedTensor sd e)
  have eq : p.tensor = signedTensor sd e := read_signedTensor sd e hu
  have dom (i j : Fin 4) : |p.tensor 1 i j| ≤ (if j=fixedAction i then 1 else 0 : ℤ) := by
    rw [eq]
    have h := (signedCoefficient_bounds sd (e 1) (e i) (e j)).1
    change |signedCoefficient sd (e 1) (e i) (e j)| ≤ (categoryTable ℂ e 1 i j : ℤ) at h
    change |signedCoefficient sd (e 1) (e i) (e j)| ≤ _
    rw [row] at h
    split <;> rename_i caseH <;> simpa [caseH] using h
  have sa : p.a=0 := abs_nonpos_iff.mp (dom 1 1)
  have sb : p.b=0 := abs_nonpos_iff.mp (dom 1 2)
  have sc : p.c=0 := abs_nonpos_iff.mp (dom 1 3)
  have se : p.e=0 := abs_nonpos_iff.mp (dom 2 3)
  let H := dimensionCharacters sd
  let v i := H.signed (e i)
  have unit : v 0=1 := by simpa [v,hu] using H.signed_unit
  have mul (i j : Fin 4) : v i*v j = ∑ k, (p.tensor i j k : ℝ) * v k := by
    rw [eq]
    exact (H.signed_product (e i) (e j)).trans (e.sum_comp _).symm
  have g := mul 1 1
  have x := mul 1 2
  have y := mul 1 3
  simp [Parameters.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,unit,sa,sb,sc,se] at g x y
  have hx : v 1=(p.d:ℝ) := x.resolve_right (H.signed_ne_zero (e 2))
  have hy : v 1=(p.f:ℝ) := y.resolve_right (H.signed_ne_zero (e 3))
  have s : p.d ^ 2=1 := by exact_mod_cast (show (p.d:ℝ)^2=1 by rw [← hx]; nlinarith)
  refine ⟨p.d,sq_eq_one_iff.mp s,hx,sa,sb,sc,rfl,se,?_⟩
  exact_mod_cast hy.symm.trans hx

/-- Rational characters distinguished by their values on the central sign object. -/
structure FixedCharacters (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    [Fintype (SimpleClass (Cover sd))] where
  sign : ℤ
  sign_cases : sign=1 ∨ sign= -1
  plus : GrothendieckRing (Cover sd) →+* ℂ
  minus : GrothendieckRing (Cover sd) →+* ℂ
  plus_value (b : Bool) (i : Fin 4) :
    plus (GrothendieckRing.of ((simpleClasses sd (b,e i)).rep)) = ![1,-1,0,0] i
  minus_value (b : Bool) (i : Fin 4) :
    minus (GrothendieckRing.of ((simpleClasses sd (b,e i)).rep)) = (if b then -1 else 1) * ![1,-(sign:ℂ),0,0] i
  distinct : plus ≠ minus
  plus_codegree : CharacterProjector.codegree plus=4
  minus_codegree : CharacterProjector.codegree minus=4

set_option maxHeartbeats 1100000 in
/-- The ordinary and signed rational characters of Proposition 5.2 lift to two
different characters of the actual cover, both of formal codegree four. -/
theorem fixed_characters (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    [Fintype (SimpleClass (Cover sd))] (hu : e 0 = fusionUnitClass ℂ)
    (row : ∀ i j, categoryTable ℂ e 1 i j = if j = fixedAction i then 1 else 0) :
    Nonempty (FixedCharacters sd e) := by
  classical
  let p := Parameters.read (signedTensor sd e)
  let n := Parameters.read (ordinaryTensor e)
  obtain ⟨r,rs,_,pa,pb,pc,pd,pe,pf⟩ := fixed_signed_normal_form sd e hu row
  have peq : p.tensor = signedTensor sd e := read_signedTensor sd e hu
  have neq : n.tensor = ordinaryTensor e := read_ordinaryTensor sd e hu
  have nr (i j : Fin 4) : n.tensor 1 i j = if j=fixedAction i then 1 else 0 := by
    rw [neq]; change (categoryTable ℂ e 1 i j:ℤ) = _
    rw [row]; split <;> rfl
  have na : n.a=0 := nr 1 1
  have nb : n.b=0 := nr 1 2
  have nc : n.c=0 := nr 1 3
  have nd : n.d=1 := nr 2 2
  have ne : n.e=0 := nr 2 3
  have nf : n.f=1 := nr 3 3
  let w (odd : Bool) : Fin 4 → ℂ := ![1, -(if odd then (r:ℂ) else 1),0,0]
  have mult (odd : Bool) (i j : Fin 4) :
      w odd i*w odd j = ∑ l, ((if odd then p.tensor i j l else n.tensor i j l : ℤ):ℂ)*w odd l := by
    change p.a=0 at pa; change p.b=0 at pb; change p.c=0 at pc; change p.d=r at pd
    change p.e=0 at pe; change p.f=r at pf
    cases odd <;> fin_cases i <;> fin_cases j <;>
      simp [w,Parameters.tensor,selfDualTable,Matrix.cons_val,Fin.sum_univ_four,
        na,nb,nc,nd,ne,nf,pa,pb,pc,pd,pe,pf] <;> rcases rs with rfl | rfl <;> norm_num
  have coeff (odd : Bool) (i j l : Fin 4) :
      ((if odd then p.tensor i j l else n.tensor i j l : ℤ):ℂ) =
        (signMultiplicity sd false (e i) (e j) (e l):ℂ) +
          (if odd then -1 else 1)*signMultiplicity sd true (e i) (e j) (e l) := by
    rw [peq,neq]
    cases odd
    · change ((fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep : ℤ):ℂ) = _
      rw [← signMultiplicity_add sd (e i) (e j) (e l)]
      push_cast; simp
    · change (signedCoefficient sd (e i) (e j) (e l):ℂ) = _
      simp [signedCoefficient,sub_eq_add_neg]
  have mk (odd : Bool) : ∃ χ : GrothendieckRing (Cover sd) →+* ℂ, ∀ b i,
      χ (GrothendieckRing.of ((simpleClasses sd (b,e i)).rep)) = (if odd && b then -1 else 1)*w odd i := by
    let v (i : SimpleClass C) := w odd (e.symm i)
    have unit : v (fusionUnitClass ℂ) = 1 := by simp [v,← hu,w]
    have prod (i j : SimpleClass C) : v i*v j = ∑ l, ((signMultiplicity sd false i j l:ℂ) +
        (if odd then -1 else 1)*signMultiplicity sd true i j l)*v l := by
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [← e.sum_comp]
      simpa [v,coeff] using mult odd i j
    obtain ⟨χ,hχ⟩ := exists_cover_character sd odd v unit prod
    exact ⟨χ,fun b i => by simpa [v] using hχ b (e i)⟩
  obtain ⟨χ,plus⟩ := mk false
  obtain ⟨ψ,minus⟩ := mk true
  have cp (b i) : χ (GrothendieckRing.of ((simpleClasses sd (b,e i)).rep)) = ![1,-1,0,0] i := by
    simpa [w] using plus b i
  have cm (b i) : ψ (GrothendieckRing.of ((simpleClasses sd (b,e i)).rep)) =
      (if b then -1 else 1)*![1,-(r:ℂ),0,0] i := by simpa [w] using minus b i
  refine ⟨⟨r,rs,χ,ψ,cp,cm,?_,?_,?_⟩⟩
  · intro h
    have p := cp true 0; have m := cm true 0
    rw [h] at p
    norm_num at p m
    exact (by norm_num : (1:ℂ) ≠ -1) (p.symm.trans m)
  · rw [CharacterProjector.codegree,← (simpleClasses sd).sum_comp, Fintype.sum_prod_type,Fintype.sum_bool,
      ← e.sum_comp (fun i => χ (GrothendieckRing.of ((simpleClasses sd (true,i)).rep))^2),
      ← e.sum_comp (fun i => χ (GrothendieckRing.of ((simpleClasses sd (false,i)).rep))^2)]
    simp [cp,Fin.sum_univ_four,Matrix.cons_val]
    norm_num
  · rw [CharacterProjector.codegree,← (simpleClasses sd).sum_comp, Fintype.sum_prod_type,Fintype.sum_bool,
      ← e.sum_comp (fun i => ψ (GrothendieckRing.of ((simpleClasses sd (true,i)).rep))^2),
      ← e.sum_comp (fun i => ψ (GrothendieckRing.of ((simpleClasses sd (false,i)).rep))^2)]
    rcases rs with rfl | rfl <;> norm_num [cm,Fin.sum_univ_four,Matrix.cons_val]

omit [Fintype (SimpleClass C)] in
/-- The fixed row follows from just the two fixed nonunit simples. -/
theorem fixed_action_of_tensor_isos (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep)
    (fx : Nonempty ((e 1).rep ⊗ (e 2).rep ≅ (e 2).rep))
    (fy : Nonempty ((e 1).rep ⊗ (e 3).rep ≅ (e 3).rep)) :
    ∀ i j, categoryTable ℂ e 1 i j = if j=fixedAction i then 1 else 0 := by
  let G := (e 1).rep
  let U := (e 0).rep
  let unit : U ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso ℂ
  let := (inv.pairing_isIso (Gᘁ : C)).2
  let square : G ⊗ G ≅ U := whiskerLeftIso G (sd (e 1)).some ≪≫
    (asIso (η_ G (Gᘁ : C))).symm ≪≫ unit.symm
  have action (i : Fin 4) : Nonempty (G ⊗ (e i).rep ≅ (e (fixedAction i)).rep) := by
    fin_cases i
    · exact ⟨whiskerLeftIso G unit ≪≫ ρ_ G⟩
    · exact ⟨square⟩
    · exact fx
    · exact fy
  intro i j
  obtain ⟨v⟩ := action i
  change Module.finrank ℂ ((e j).rep ⟶ G ⊗ (e i).rep) = _
  rw [(Linear.homCongr ℂ (Iso.refl _) v).finrank_eq,simpleClass_hom_finrank]
  simp

/-- The free-action case leaves only the fixed row in a putative counterexample. -/
theorem fixed_action_of_nonspherical (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ)
    (inv : IsTensorInvertible (e 1).rep) (ns : ¬ AdmitsSphericalStructure C) :
    ∀ i j, categoryTable ℂ e 1 i j = if j = fixedAction i then 1 else 0 := by
  have hr : Fintype.card (SimpleClass C) = 4 := by simpa using (Fintype.card_congr e).symm
  have gu : e 1 ≠ fusionUnitClass ℂ := hu ▸ e.injective.ne (by decide : (1:Fin 4) ≠ 0)
  have fixed (i : Fin 4) (i0 : i ≠ 0) (i1 : i ≠ 1) : Nonempty ((e 1).rep ⊗ (e i).rep ≅ (e i).rep) := by
    by_contra h
    exact ns (spherical_of_moved_simple sd hr (e 1) (e i) inv gu (hu ▸ e.injective.ne i0) (e.injective.ne i1) h)
  exact fixed_action_of_tensor_isos sd e hu inv
    (fixed 2 (by decide) (by decide)) (fixed 3 (by decide) (by decide))

/-- In a putative nonspherical category a nonunit invertible simple fixes
each remaining simple. This forces both codegree-four characters on the cover. -/
theorem fixed_characters_of_nonspherical (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    [Fintype (SimpleClass (Cover sd))] (hu : e 0 = fusionUnitClass ℂ)
    (inv : IsTensorInvertible (e 1).rep) (ns : ¬ AdmitsSphericalStructure C) :
    Nonempty (FixedCharacters sd e) :=
  fixed_characters sd e hu (fixed_action_of_nonspherical sd e hu inv ns)


end CatLib.RankFour

