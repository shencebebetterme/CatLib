/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 19:58:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.GradingDescent
public import CatLib.FusionCategory.GradedComponents
public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity
public import CatLib.FusionRing.Dimension.FusionFPDimension

/-! # The two rank-two components of a rank-four fusion category -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped Classical
namespace CatLib.RankFour

/-- A two-dimensional nonnegative integer action of the Fibonacci generator has
the Fibonacci matrix up to switching the two indices. Equal component dimensions
force one of the two simple dimensions to be one. -/
theorem fibonacci_component_dimension_one {f x y : ℝ} (hf : 0 < f) (hx : 0 < x) (hy : 0 < y)
    (fib : f ^ 2 = 1 + f) (mass : x ^ 2 + y ^ 2 = 1 + f ^ 2)
    (a b c d : ℕ) (first : f*x = a*x + b*y) (second : f*y = c*x + d*y) :
    x = 1 ∨ y = 1 := by
  have lower : 1 < f := by
    by_contra! h
    nlinarith [mul_nonneg hf.le (sub_nonneg.mpr h)]
  have upper : f < 2 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ f+1)]
  have ax : (a : ℝ) * x ≤ f*x := by nlinarith [mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hy.le]
  have al := le_of_mul_le_mul_right ax hx
  have dy : (d : ℝ) * y ≤ f*y := by nlinarith [mul_nonneg (Nat.cast_nonneg c : (0 : ℝ) ≤ c) hx.le]
  have dl := le_of_mul_le_mul_right dy hy
  have ha : a < 2 := by exact_mod_cast al.trans_lt upper
  have hd : d < 2 := by exact_mod_cast dl.trans_lt upper
  have s₁ : (f-a)*x = b*y := by linarith
  have s₂ : (f-d)*y = c*x := by linarith
  have det : (f-a)*(f-d) = (b*c : ℕ) := by
    apply mul_right_cancel₀ (mul_pos hx hy).ne'
    calc _ = ((f-a)*x)*((f-d)*y) := by ring
         _ = _ := by rw [s₁,s₂]; push_cast; ring
  have mixed : a+d=1 := by
    by_contra h
    have split : a = 0 ∧ d = 0 ∨ a = 1 ∧ d = 1 := by omega
    rcases split with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [Nat.cast_zero,sub_zero] at det
      have lo : 2 < b*c := by exact_mod_cast (show (2 : ℝ) < (b*c : ℕ) by nlinarith)
      have hi : b*c < 3 := by exact_mod_cast (show ((b*c : ℕ) : ℝ) < 3 by nlinarith)
      omega
    · simp only [Nat.cast_one] at det
      have lo : 0 < b*c := by exact_mod_cast (show (0 : ℝ) < (b*c : ℕ) by nlinarith [sq_pos_of_pos (sub_pos.mpr lower)])
      have hi : b*c < 1 := by exact_mod_cast (show ((b*c : ℕ) : ℝ) < 1 by nlinarith)
      omega
  have one (m n : ℝ) (pm : 0 < m) (hn : n=f*m) (hm : m^2+n^2=1+f^2) : m=1 := by
    have sq : m^2=1 := by
      apply mul_right_cancel₀ (by positivity : (1+f^2) ≠ 0)
      rw [hn] at hm
      nlinarith
    nlinarith
  have case_ : a=0 ∧ d=1 ∨ a=1 ∧ d=0 := by omega
  rcases case_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [Nat.cast_zero, Nat.cast_one, sub_zero] at det
    have bc : b*c=1 := by exact_mod_cast (show ((b*c : ℕ) : ℝ)=1 by nlinarith)
    have hb : b = 1 := Nat.dvd_one.mp ⟨c,bc.symm⟩
    subst b
    exact Or.inl (one x y hx (by simpa using first.symm) mass)
  · simp only [Nat.cast_zero, Nat.cast_one, sub_zero] at det
    have bc : b*c=1 := by exact_mod_cast (show ((b*c : ℕ) : ℝ)=1 by nlinarith)
    have hc : c = 1 := Nat.dvd_one.mp ⟨b,by simpa [mul_comm] using bc.symm⟩
    subst c
    exact Or.inr (one y x hy (by simpa using second.symm) (by linarith))

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A simple of dimension one has its categorical dual as a tensor inverse. -/
theorem invertible_of_dimension_one (i : SimpleClass C)
    (hi : (fusionBasedRingData (C := C) ℂ).fpDim ((fusionBasedRingData ℂ).basis i) = 1) :
    IsTensorInvertible i.rep := by
  classical
  let B := fusionBasedRingData (C := C) ℂ
  let u := fusionUnitClass (C := C) ℂ
  have iso (r s : SimpleClass C) (mul : B.basis r * B.basis s = 1) :
      Nonempty (r.rep ⊗ s.rep ≅ 𝟙_ C) := by
    obtain ⟨e⟩ := iso_of_simple_multiplicities ℂ (r.rep ⊗ s.rep) u (fun l => by
      have eq := congrArg (fun a => (fusionClassBasis ℂ).repr a l) mul
      change (fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) r * (fusionClassBasis ℂ) s) l = _ at eq
      rw [fusionClassBasis_mul_coeff,← fusionClassBasis_unit ℂ,Module.Basis.repr_self] at eq
      by_cases h : l = u <;> simp [Finsupp.single_apply,u,eq_comm] at h eq ⊢ <;> split_ifs at eq ⊢ <;> exact_mod_cast eq)
    exact ⟨e ≪≫ fusionUnitClassRepIso ℂ⟩
  obtain ⟨left,right⟩ := B.basis_mul_dual_eq_one_of_fpDim_eq_one (fusionBasedRingData_isFusion ℂ).2 i hi
  exact ⟨(B.dual i).rep,iso _ _ left,iso _ _ right⟩

private theorem sum_pair_of_support {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (v : ι → M) (x y : ι) (ne : x ≠ y) (supp : ∀ i, i ≠ x → i ≠ y → v i = 0) :
    ∑ i, v i = v x + v y := by
  classical
  rw [← Finset.sum_pair ne]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
    supp i (by simpa using (fun e => hi (by simp [e]))) (by simpa using (fun e => hi (by simp [e]))))).symm

variable {G : Type*} [Group G] [Fintype G] [Nontrivial G]
  (γ : FusionGrading ℂ C G) (hf : γ.IsFaithful)
set_option backward.isDefEq.respectTransparency false

include hf in
/-- The four simple dimensions of a non-weakly-integral faithfully graded rank-four
category are one or the golden ratio, and a nonunit simple is invertible. -/
theorem graded_fibonacci_dimensions (hr : Fintype.card (SimpleClass C) = 4)
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    (∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep) ∧
      ∃ φ : ℝ, 1 < φ ∧ φ < 2 ∧ ∀ i : SimpleClass C,
        let d := (fusionBasedRingData (C := C) ℂ).fpDim ((fusionBasedRingData ℂ).basis i)
        d = 1 ∨ d = φ := by
  classical
  let B := fusionBasedRingData (C := C) ℂ
  have hB : B.IsUnital := (fusionBasedRingData_isFusion ℂ).2
  let D := B.fpDimRingHom hB (B.isTransitive_of_unital hB)
  let d (i : SimpleClass C) := D (B.basis i)
  have pos (i : SimpleClass C) : 0 < d i := B.fpDim_basis_pos hB (B.isTransitive_of_unital hB) i
  let u := fusionUnitClass (C := C) ℂ
  have du : d u = 1 := by change D (fusionClassBasis ℂ _) = 1; rw [fusionClassBasis_unit,map_one]
  let E := γ.Component 1
  let := γ.neutralFusionCategory
  let e := FusionGrading.componentSimpleEquiv γ 1
  let : Finite (SimpleClass E) := Finite.of_equiv _ e.symm
  let := Fintype.ofFinite (SimpleClass E)
  have card := (grading_two_by_two γ hf hr nw).2
  have rank : Fintype.card (SimpleClass E) = 2 := (Fintype.card_congr e).trans (by
    rw [← Nat.card_eq_fintype_card]; exact card 1)
  obtain ⟨P⟩ := RankTwo.nonempty_presentation ℂ E rank
  let u' := fusionUnitClass (C := E) ℂ
  let f := (e P.x).val
  let F := (γ.component ℂ C 1).ι
  let : PreservesFiniteLimits F := (FusionGrading.componentExact γ 1).1
  let : PreservesFiniteColimits F := (FusionGrading.componentExact γ 1).2
  have eu : (e u').val = u := by
    rw [show (e u').val = _ from FusionGrading.componentSimpleEquiv_val γ 1 u']
    let := FusionGrading.simple_underlying γ u'.rep
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    exact SimpleClass.of_eq_iff.mpr ⟨F.mapIso (fusionUnitClassRepIso ℂ)⟩
  have fn : f ≠ u := fun h => P.ne_unit (e.injective (Subtype.ext (h.trans eu.symm)))
  have df : γ.degree f = 1 := (e P.x).property
  have dun : γ.degree u = 1 := FusionGrading.degree_unit γ
  have neutral (j : SimpleClass C) (hj : γ.degree j = 1) : j = u ∨ j = f := by
    obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    have ev : (e i).val = j := congrArg Subtype.val hi
    rcases P.labels i with h | h
    · exact Or.inl (ev.symm.trans ((congrArg (fun q => (e q).val) h).trans eu))
    · exact Or.inr (ev.symm.trans (congrArg (fun q => (e q).val) h))
  let χ := D.comp (grothendieckFusionEquiv (C := C) ℂ).toRingHom
  let ψ := ModularDimension.pullCharacter F χ
  have pf : ψ (GrothendieckRing.of P.x.rep) = d f := by
    let := FusionGrading.simple_underlying γ P.x.rep
    have iso : f.rep ≅ P.x.rep.obj := SimpleClass.repOfIso P.x.rep.obj
    rw [show ψ (GrothendieckRing.of P.x.rep) = χ (GrothendieckRing.of (F.obj P.x.rep)) from GrothendieckRing.lift_of ..]
    change χ (GrothendieckRing.of P.x.rep.obj) = _
    rw [← GrothendieckRing.of_iso iso]
    change D (grothendieckFusionEquiv ℂ (GrothendieckRing.of f.rep)) = d f
    rw [grothendieckFusionEquiv_of, fusionObjectClass_rep]; rfl
  have sq : (d f)^2 = 1 + (P.n : ℝ) * d f := by
    let H := ψ.comp P.ringEquiv.toRingHom
    have gen : H QuadraticAlgebra.omega = d f := (congrArg ψ P.generator).trans pf
    have h := congrArg H (@QuadraticAlgebra.omega_mul_omega_eq_add ℤ 1 (P.n : ℤ) _)
    simpa only [map_mul,map_add,map_zsmul,map_one,one_smul,zsmul_eq_mul,Int.cast_natCast,map_intCast,map_natCast,gen,pow_two] using h
  obtain ⟨g,ng⟩ := exists_ne (1 : G)
  let ei : Fin 2 ≃ {i // γ.degree i = g} := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]; exact card g)).symm
  let x := (ei 0).val
  let y := (ei 1).val
  have xy : x ≠ y := fun h => (by decide : (0 : Fin 2) ≠ 1) (ei.injective (Subtype.ext h))
  have xg : γ.degree x = g := (ei 0).property
  have yg : γ.degree y = g := (ei 1).property
  have full (i : SimpleClass C) (hi : γ.degree i = g) : i=x ∨ i=y := by
    obtain ⟨j,hj⟩ := ei.surjective ⟨i,hi⟩
    fin_cases j
    · exact Or.inl (congrArg Subtype.val hj).symm
    · exact Or.inr (congrArg Subtype.val hj).symm
  have pairMass {r : G} (i j : SimpleClass C) (ne : i ≠ j) (ir : γ.degree i = r) (jr : γ.degree j = r)
      (all : ∀ l, γ.degree l = r → l=i ∨ l=j) :
      B.componentFPDim γ r = d i^2 + d j^2 := by
    change ∑ l, (if γ.degree l = r then d l^2 else 0) = _
    rw [sum_pair_of_support _ i j ne (fun l hi hj => by simp [show γ.degree l ≠ r from fun p => (all l p).elim hi hj])]
    simp [ir,jr]
  obtain h | h := Nat.le_one_iff_eq_zero_or_eq_one.mp (P.coefficient_le_one rank)
  · have one : d f = 1 := by
      rw [h] at sq
      norm_num at sq
      exact sq.resolve_right (by linarith [pos f])
    exfalso
    apply nw
    refine ⟨(Fintype.card G : ℤ)*2, ?_⟩
    rw [fusionGlobalFPDim_eq_basedRing]
    change B.globalFPDim = _
    rw [B.globalFPDim_eq_card_mul_neutral γ hB hf,pairMass u f fn.symm dun df neutral,du,one]
    push_cast
    ring
  have fib : (d f)^2 = 1+d f := by simpa [h] using sq
  have lower : 1 < d f := by
    by_contra! h'
    nlinarith [mul_nonneg (pos f).le (sub_nonneg.mpr h')]
  have upper : d f < 2 := by
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (by linarith : 0 ≤ d f+1)]
  have mass := B.componentFPDim_eq_neutral γ hB hf g
  rw [pairMass x y xy xg yg full,pairMass u f fn.symm dun df neutral,du,one_pow] at mass
  let N (i j l : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep l.rep
  have mul (i j : SimpleClass C) : d i * d j = ∑ l, (N i j l : ℝ) * d l := by
    change D (B.basis i) * D (B.basis j) = _
    rw [← map_mul,← B.sum_coeff_smul, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [zsmul_eq_mul,map_mul,map_intCast]
    change ((fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) i * (fusionClassBasis ℂ) j) l : ℝ) * _ = _
    rw [fusionClassBasis_mul_coeff,Int.cast_natCast]
  have action (i : SimpleClass C) (gi : γ.degree i = g) :
      d f * d i = (N f i x : ℝ)*d x + (N f i y : ℝ)*d y := by
    rw [mul]
    apply sum_pair_of_support _ x y xy
    intro l nx ny
    have z : N f i l = 0 := by
      by_contra non
      have nz : B.coeff f i l ≠ 0 := by
        change (fusionClassBasis ℂ).repr ((fusionClassBasis ℂ) f * (fusionClassBasis ℂ) i) l ≠ 0
        rw [fusionClassBasis_mul_coeff]; exact_mod_cast non
      have dl := γ.mul_degree f i l nz
      rw [df,gi,one_mul] at dl
      exact (full l dl).elim nx ny
    simp [z]
  have cases := fibonacci_component_dimension_one (pos f) (pos x) (pos y) fib mass
    _ _ _ _ (action x xg) (action y yg)
  constructor
  · rcases cases with one | one
    · exact ⟨x,fun e => ng (xg.symm.trans (e ▸ dun)),invertible_of_dimension_one x one⟩
    · exact ⟨y,fun e => ng (yg.symm.trans (e ▸ dun)),invertible_of_dimension_one y one⟩
  refine ⟨d f,lower,upper,fun i => ?_⟩
  change d i = 1 ∨ d i = d f
  by_cases hi : γ.degree i = 1
  · rcases neutral i hi with rfl | rfl
    · exact Or.inl du
    · exact Or.inr rfl
  have two := (grading_two_by_two γ hf hr nw).1
  have hg : γ.degree i = g := by
    by_contra bad
    have sub : ({1,g,γ.degree i} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
    have bound := Finset.card_le_card sub
    simp [Ne.symm hi,Ne.symm ng,Ne.symm bad,two] at bound
  rcases full i hg with rfl | rfl <;> rcases cases with one | one
  · exact Or.inl one
  · exact Or.inr (by nlinarith [pos x,pos f])
  · exact Or.inr (by nlinarith [pos y,pos f])
  · exact Or.inl one

include hf in
/-- Lemma 6.4. A nontrivially faithfully graded rank-four category has an
invertible nonunit simple whenever it is not weakly integral. -/
theorem invertible_of_grading_of_not_weaklyIntegral (hr : Fintype.card (SimpleClass C) = 4)
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep :=
  (graded_fibonacci_dimensions γ hf hr nw).1

end CatLib.RankFour
