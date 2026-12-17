/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:59:23 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicCharacter
public import CatLib.Classification.RankThree.Cubic.CyclotomicComplex
public import CatLib.LinearAlgebra.CharacterAverages
public import Mathlib.RingTheory.Trace.Basic

/-! # The cubic Frobenius trace formula in the rank-four simple basis -/
@[expose] public section
noncomputable section
open IntermediateField Matrix
open scoped Classical
namespace CatLib.RankFour.Parameters

def cubicCharacterMatrix (r : Fin 4 → ℤ) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)) (d : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ := Fin.cons (fun i => (r i:ℂ)) (fun t j => τ t (d j))

def cubicCodegrees (r : Fin 4 → ℤ) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)) (d : Fin 4 → ℂ) : Fin 4 → ℂ :=
  Fin.cons (∑ i,(r i:ℂ)^2) (fun t => τ t (∑ i,d i^2))

/-- The rational character and the three complex embeddings of its cubic
complement, with the orthogonality and codegrees of all four rows. -/
structure CubicFrame (P : Parameters) (d : Fin 4 → ℂ) where
  r : Fin 4 → ℤ
  rational : P.IsCharacter r
  σ : Fin 3 ≃ (adjoin ℚ (Set.range d) →ₐ[ℚ] ℂ)
  τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)
  lift_eq : ∀ i (x : adjoin ℚ (Set.range d)), τ i x=σ i x
  unit : ∀ i, cubicCharacterMatrix r τ d i 0=1
  diag : ∀ i, cubicCharacterMatrix r τ d i ⬝ᵥ cubicCharacterMatrix r τ d i = cubicCodegrees r τ d i
  nz : ∀ i, cubicCodegrees r τ d i ≠ 0
  orthogonal : ∀ i j, i≠j → cubicCharacterMatrix r τ d i ⬝ᵥ cubicCharacterMatrix r τ d j = 0

/-- The four distinct character rows form an orthogonal frame. -/
theorem cubic_frame (P : Parameters) {d : Fin 4 → ℂ} (char : P.IsCharacter d)
    (degree : Module.finrank ℚ (adjoin ℚ (Set.range d))=3) (nz : ∑ i,d i^2 ≠0) :
    Nonempty (CubicFrame P d) := by
  classical
  let K := adjoin ℚ (Set.range d)
  let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [degree]; decide)
  obtain ⟨r,rc,ort,_⟩ := P.rational_character_of_cubic char degree
  have fpos : 0 < ∑ i,(r i:ℝ)^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨0,Finset.mem_univ _,by simp [rc.1]⟩
  have fnz : ∑ i,(r i:ℂ)^2≠0 := by exact_mod_cast fpos.ne'
  obtain ⟨σ,τ,agree,_⟩ := RankThree.three_complex_lifts K degree
  let c : Fin 3 → Fin 4 → ℂ := fun t i => τ t (d i)
  let R : Matrix (Fin 4) (Fin 4) ℂ := Fin.cons (fun i => (r i:ℂ)) c
  have sep : Function.Injective c := by
    intro i j row
    have f : (τ i).toAlgHom.comp K.val=(τ j).toAlgHom.comp K.val := by
      apply adjoin_algHom_ext ℚ
      rintro _ ⟨l,rfl⟩
      exact congrFun row l
    apply σ.injective
    ext z
    exact (agree i z).symm.trans ((DFunLike.congr_fun f z).trans (agree j z))
  have mixed (i) : (fun j => (r j:ℂ)) ≠ c i := by
    intro same
    have z := congrArg (τ i) ort
    simp only [map_sum,map_mul,map_intCast,map_zero] at z
    apply fnz
    convert z using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [sq]
    exact congrArg ((r j:ℂ)*·) (congrFun same j)
  have distinct : Function.Injective R := by
    intro i j eq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (mixed j eq).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (mixed i eq.symm).elim
      | succ j => exact congrArg Fin.succ (sep eq)
  have ch (i) : P.IsCharacter (R i) := by
    cases i using Fin.cases with
    | zero =>
      change P.IsCharacter (fun j => (r j:ℂ))
      constructor
      · change (r 0:ℂ)=1
        exact_mod_cast rc.1
      · intro i j
        change (r i:ℂ)*r j=∑ k,(P.tensor i j k:ℂ)*r k
        exact_mod_cast rc.2 i j
    | succ t =>
      change P.IsCharacter (c t)
      exact ⟨by simp [c,char.1],fun i j => by simpa [c] using congrArg (τ t) (char.2 i j)⟩
  let D : Fin 4 → ℂ := Fin.cons (∑ i,(r i:ℂ)^2) (fun j => τ j (∑ i,d i^2))
  have diag (i) : R i ⬝ᵥ R i=D i := by
    cases i using Fin.cases <;> simp [R,D,c,dotProduct,pow_two]
  have DN (i) : D i≠0 := by
    cases i using Fin.cases with
    | zero => exact fnz
    | succ i => exact (map_ne_zero (τ i)).mpr nz
  have ortho (i j) (ne : i ≠ j) : R i ⬝ᵥ R j=0 :=
    symmetric_table_characters_orthogonal (fun i j k => (P.tensor i j k:ℂ))
      (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl)
      (ch i).2 (ch j).2 (fun e => ne (distinct e))
  exact ⟨⟨r,rc,σ,τ,agree,fun i => (ch i).1,diag,DN,ortho⟩⟩

/-- Equation (8.1). The contribution complementary to the trace from the
cubic dimension field is the rational character divided by its codegree. -/
theorem cubic_trace_formula (P : Parameters) {d : Fin 4 → ℂ} (char : P.IsCharacter d)
    (degree : Module.finrank ℚ (adjoin ℚ (Set.range d))=3)
    (nz : ∑ i,d i^2 ≠0) :
    let K := adjoin ℚ (Set.range d)
    let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
    ∃ r : Fin 4 → ℤ, P.IsCharacter r ∧ ∀ j,
      ((Algebra.trace ℚ K (x j / ∑ i,x i^2) : ℚ):ℂ) +
        (r j:ℂ)/(∑ i,(r i:ℂ)^2) = if j=0 then 1 else 0 := by
  classical
  let K := adjoin ℚ (Set.range d)
  let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [degree]; decide)
  obtain ⟨F⟩ := P.cubic_frame char degree nz
  let r := F.r
  let σ := F.σ
  let τ := F.τ
  let c (t : Fin 3) (i : Fin 4) := τ t (d i)
  let R : Matrix (Fin 4) (Fin 4) ℂ := Fin.cons (fun i => (r i:ℂ)) c
  let D : Fin 4 → ℂ := Fin.cons (∑ i,(r i:ℂ)^2) (fun j => τ j (∑ i,d i^2))
  refine ⟨r,F.rational,fun j => ?_⟩
  have col := character_weighted_columns 0 R F.unit D F.diag F.nz F.orthogonal j
  rw [Fin.sum_univ_succ] at col
  let v := x j / ∑ i,x i^2
  have tr : ((Algebra.trace ℚ K v:ℚ):ℂ)=∑ i,τ i (d j/(∑ l,d l^2)) := by
    change algebraMap ℚ ℂ (Algebra.trace ℚ K v) = _
    refine (trace_eq_sum_embeddings ℂ (x:=v)).trans ((σ.sum_comp (fun f => f v)).symm.trans ?_)
    exact Finset.sum_congr rfl (fun i _ => (F.lift_eq i v).symm.trans (by simp [v,x,τ]))
  change ((Algebra.trace ℚ K v:ℚ):ℂ) + _=_
  rw [tr,add_comm]
  simpa only [R,D,c,Fin.cons_zero,Fin.cons_succ,map_div₀] using col

end CatLib.RankFour.Parameters
