/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:53:05 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicMinimalMass
public import CatLib.Classification.RankFour.CharacterSpectrum
public import CatLib.Classification.RankFour.FixedQuadraticDescent

/-! # Characters of formal codegree two in rank four

The unit coordinate contributes one to the sum of squares. Each remaining
coordinate is a totally real algebraic integer bounded by one in every
embedding. Kronecker's theorem determines all the coordinates, for the
ordinary and signed tables alike.
-/
@[expose] public section
noncomputable section
open CategoryTheory IntermediateField Matrix CatLib.SelfDualSphericalization
open scoped Classical
namespace CatLib.RankFour

/-- A complex character of codegree two has exactly one nonzero nonunit
coordinate, and that coordinate is a sign. -/
theorem Parameters.IsCharacter.support_of_codegree_two {P : Parameters} {a : Fin 4 → ℂ}
    (ha : P.IsCharacter a) (mass : ∑ i,a i^2=2) :
    ∃ j≠0, (a j=1 ∨ a j= -1) ∧ ∀ i,i≠0 → i≠j → a i=0 := by
  let K := adjoin ℚ (Set.range a)
  let x (i : Fin 4) : K := ⟨a i, subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  let : NumberField K := { to_finiteDimensional := finiteDimensional_adjoin (fun z hz => by
    obtain ⟨i,rfl⟩ := hz
    exact (ha.integral i).tower_top (A:=ℚ)) }
  have sum : ∑ i,x i^2=2 := by
    apply Subtype.ext
    calc
      _ = ∑ i,a i^2 := by simp [x]
      _ = 2 := mass
      _ = _ := (map_ofNat K.val.toRingHom 2).symm
  have one : x 0=1 := Subtype.ext ha.1
  have mult (i j) : x i*x j=∑ l,(P.tensor i j l:K)*x l := by
    apply Subtype.ext
    simpa [x] using ha.2 i j
  have values (j : Fin 4) (jne : j≠0) : a j=0 ∨ a j=1 ∨ a j= -1 := by
    by_cases zero : a j=0
    · exact Or.inl zero
    right
    have val (φ : K →+* ℂ) : ‖φ (x j)‖≤1 := by
      let b (i) := φ (x i)
      have ch : P.IsCharacter b := ⟨by simp [b,one],fun i l => by simpa [b] using congrArg φ (mult i l)⟩
      have sm : ∑ i,(b i).re^2=2 := by
        apply Complex.ofReal_injective
        simpa only [Complex.ofReal_sum,Complex.ofReal_pow,ch.real,b,map_sum,map_pow,map_ofNat,
          Complex.ofReal_ofNat] using congrArg φ sum
      rw [Fin.sum_univ_four,ch.1] at sm
      change ‖b j‖ ≤ 1
      rw [←ch.real j,Complex.norm_real,Real.norm_eq_abs]
      norm_num at sm
      apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs,one_pow]
      fin_cases j
      · contradiction
      · change (b 1).re^2≤1; linarith only [sm,sq_nonneg ((b 2).re),sq_nonneg ((b 3).re)]
      · change (b 2).re^2≤1; linarith only [sm,sq_nonneg ((b 1).re),sq_nonneg ((b 3).re)]
      · change (b 3).re^2≤1; linarith only [sm,sq_nonneg ((b 1).re),sq_nonneg ((b 2).re)]
    have nz : x j≠0 := fun e => zero (congrArg Subtype.val e)
    have int : IsIntegral ℤ (x j) := (isIntegral_algebraMap_iff (A:=K) (B:=ℂ)).mp (ha.integral j)
    obtain ⟨n,np,po⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ nz int val
    have law : (a j)^n=1 := congrArg Subtype.val po
    have norm : ‖a j‖=1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one np.ne').mp
      (by rw [←norm_pow,law,norm_one,one_pow])
    rw [←ha.real j,Complex.norm_real,Real.norm_eq_abs] at norm
    have square := congrArg ((· ^ 2) : ℝ → ℝ) norm
    rw [sq_abs,one_pow] at square
    exact sq_eq_one_iff.mp (by rw [←ha.real j,←Complex.ofReal_pow,square,Complex.ofReal_one])
  have small := congrArg Complex.re mass
  rcases values 1 (by decide) with a1|a1|a1 <;>
    rcases values 2 (by decide) with a2|a2|a2 <;>
    rcases values 3 (by decide) with a3|a3|a3 <;>
    norm_num [Fin.sum_univ_four,ha.1,a1,a2,a3] at small
  all_goals
    first
    | refine ⟨1,by decide,Or.inl a1,?_⟩
    | refine ⟨1,by decide,Or.inr a1,?_⟩
    | refine ⟨2,by decide,Or.inl a2,?_⟩
    | refine ⟨2,by decide,Or.inr a2,?_⟩
    | refine ⟨3,by decide,Or.inl a3,?_⟩
    | refine ⟨3,by decide,Or.inr a3,?_⟩
    intro i h k
    fin_cases i <;> first | contradiction | assumption

/-- After putting the second supported coordinate in position one, the
character equations give the signed fixed-quotient presentation (7.1). -/
theorem Parameters.fixedQuotient_of_two_row {P : Parameters} {a : Fin 4 → ℂ}
    (ha : P.IsCharacter a) (assoc : Associative P.tensor) (sign : a 1=1 ∨ a 1= -1)
    (zero2 : a 2=0) (zero3 : a 3=0) :
    ∃ (s : ℤ) (Q : FixedQuotient), (s=1 ∨ s= -1) ∧ a 1= -(s:ℂ) ∧ P.tensor=Q.tensor s := by
  have A := ha.2 1 1
  have B := ha.2 1 2
  have C := ha.2 1 3
  have D := ha.2 2 2
  have E := ha.2 2 3
  have F := ha.2 3 3
  rcases sign with pos|neg
  all_goals
    simp [Parameters.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,ha.1, *] at A B C D E F
  · obtain ⟨Q,hQ⟩ := FixedQuotient.of_associative (t:=P) (s:= -1) (Or.inr rfl) assoc
      (by exact_mod_cast A) (by exact_mod_cast B.symm) (by exact_mod_cast C.symm)
      (by exact_mod_cast (show (P.d:ℂ)= -1 by linear_combination -D))
      (by exact_mod_cast E.symm) (by exact_mod_cast (show (P.f:ℂ)= -1 by linear_combination -F))
    exact ⟨-1,Q,Or.inr rfl,by simpa using pos,hQ⟩
  · obtain ⟨Q,hQ⟩ := FixedQuotient.of_associative (t:=P) (s:=1) (Or.inl rfl) assoc
      (by exact_mod_cast A) (by exact_mod_cast B) (by exact_mod_cast C)
      (by exact_mod_cast (show (P.d:ℂ)=1 by linear_combination D))
      (by exact_mod_cast E) (by exact_mod_cast (show (P.f:ℂ)=1 by linear_combination F))
    exact ⟨1,Q,Or.inl rfl,by simpa using neg,hQ⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- For either table of an actual category, a codegree-two character
produces a numbering and the associated fixed-quotient table. -/
theorem fixed_table_of_codegree_two (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (signed : Bool) {a : Fin 4 → ℂ}
    (ha : (Parameters.read (if signed then signedTensor sd e else ordinaryTensor e)).IsCharacter a)
    (mass : ∑ i,a i^2=2) :
    ∃ (f : Fin 4 ≃ SimpleClass C) (s : ℤ) (Q : FixedQuotient), f 0=fusionUnitClass ℂ ∧
      (s=1 ∨ s= -1) ∧ (if signed then signedTensor sd f else ordinaryTensor f)=Q.tensor s := by
  obtain ⟨j,jn,sg,zeros⟩ := ha.support_of_codegree_two mass
  let w := Equiv.swap 1 j
  let f := w.trans e
  have w0 : w 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4)≠1) jn.symm
  have w1 : w 1=j := Equiv.swap_apply_left ..
  have fu : f 0=fusionUnitClass ℂ := (congrArg e w0).trans hu
  let t (l : Fin 4 ≃ SimpleClass C) := if signed then signedTensor sd l else ordinaryTensor l
  have read (l : Fin 4 ≃ SimpleClass C) (lu : l 0=fusionUnitClass ℂ) : (Parameters.read (t l)).tensor=t l := by
    cases signed
    exacts [read_ordinaryTensor sd l lu,read_signedTensor sd l lu]
  have reindex (i k m) : t f i k m=t e (w i) (w k) (w m) := by cases signed <;> rfl
  have char : (Parameters.read (t f)).IsCharacter (a ∘ w) := by
    refine ⟨by simpa [w0] using ha.1,fun i k => ?_⟩
    have eq := ha.2 (w i) (w k)
    change _ = ∑ m,((Parameters.read (t e)).tensor _ _ m:ℂ)*a m at eq
    rw [read e hu,← Equiv.sum_comp w] at eq
    simpa only [Function.comp_apply,read f fu,reindex] using eq
  have assoc : Associative (Parameters.read (t f)).tensor := by
    rw [read f fu]
    cases signed
    exacts [ordinaryTensor_associative f,signedTensor_associative sd f]
  have zero (i : Fin 4) (h0 : i≠0) (h1 : i≠1) : (a ∘ w) i=0 :=
    zeros _ (fun eq => h0 (w.injective (eq.trans w0.symm))) (fun eq => h1 (w.injective (eq.trans w1.symm)))
  obtain ⟨s,Q,sign,_,tab⟩ := Parameters.fixedQuotient_of_two_row char assoc (by simpa [w1] using sg)
    (zero 2 (by decide) (by decide)) (zero 3 (by decide) (by decide))
  exact ⟨f,s,Q,fu,sign,(read f fu).symm.trans tab⟩

/-- The fixed-quotient presentation can be recognized directly from the
ordinary or signed Casimir polynomial. -/
theorem fixed_table_of_casimir_two (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (signed : Bool)
    (root : (tensorCasimirPolynomial (if signed then signedTensor sd e else ordinaryTensor e)).eval 2=0) :
    ∃ (f : Fin 4 ≃ SimpleClass C) (s : ℤ) (Q : FixedQuotient), f 0=fusionUnitClass ℂ ∧
      (s=1 ∨ s= -1) ∧ (if signed then signedTensor sd f else ordinaryTensor f)=Q.tensor s := by
  let t := if signed then signedTensor sd e else ordinaryTensor e
  have tab : (Parameters.read t).tensor=t := by
    cases signed
    exacts [read_ordinaryTensor sd e hu,read_signedTensor sd e hu]
  have assoc : Associative t := by
    cases signed
    exacts [ordinaryTensor_associative e,signedTensor_associative sd e]
  obtain ⟨a,ha,mass⟩ := (Parameters.read t).exists_character_of_casimir_root (by rwa [tab]) 2 (by rwa [tab])
  exact fixed_table_of_codegree_two sd e hu signed ha mass

/-- An ordinary Casimir root two forces a nonunit invertible simple and
hence bounds the global Frobenius–Perron dimension in every nonspherical
self-dual rank-four category. -/
theorem ordinary_casimir_two_cutoff (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (root : (tensorCasimirPolynomial (ordinaryTensor e)).eval 2=0) :
    fusionGlobalFPDim (C:=C) ℂ < 1000 := by
  obtain ⟨f,s,Q,fu,_,tab⟩ := fixed_table_of_casimir_two sd e hu false root
  change ordinaryTensor f=Q.tensor s at tab
  let H := dimensionCharacters sd
  let d (i : Fin 4) := H.ordinary (f i)
  have prod (i j) : d i*d j=∑ l,(Q.tensor s i j l:ℝ)*d l := by
    rw [←tab]
    simpa [ordinaryTensor,categoryTable,d] using (H.ordinary_product (f i) (f j)).trans (f.sum_comp _).symm
  have square := prod 1 1
  have d0 : d 0=1 := by change H.ordinary (f 0)=1;rw [fu,H.ordinary_unit]
  simp [FixedQuotient.tensor,selfDualTable,Fin.sum_univ_four,Matrix.cons_val,d0] at square
  have d1 : d 1=1 := by nlinarith only [square,H.positive (f 1)]
  have dc : (categoryTable ℂ f).DimensionCharacter d := ⟨fun i => H.positive _,fun i j =>
    (H.ordinary_product (f i) (f j)).trans (f.sum_comp _).symm⟩
  apply nonspherical_invertible_globalFPDim_lt sd f fu _ ns
  apply invertible_of_dimension_one
  have eq : fusionFPDim ℂ (f 1).rep=1 := (categoryTable_fpDim ℂ f 1).symm.trans ((dc.fpDim_eq 1).trans d1)
  rwa [fusionFPDim_eq_basedRing,fusionObjectClass_rep] at eq

end CatLib.RankFour
