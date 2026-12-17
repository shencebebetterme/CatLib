/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:11:37 +08:00
-/
module

public import CatLib.Classification.RankFour.CubicDiscriminant
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Minimal rational codegree for a rank-four self-dual character -/
@[expose] public section
noncomputable section
open IntermediateField Matrix
open scoped Classical ComplexConjugate
namespace CatLib.RankFour.Parameters

variable {P : Parameters} {d : Fin 4 → ℂ}

/-- Real symmetric integral multiplication matrices force every character row
to be fixed by complex conjugation. -/
theorem IsCharacter.real (h : P.IsCharacter d) (j : Fin 4) : ((d j).re:ℂ)=d j := by
  apply Complex.conj_eq_iff_re.mp
  by_contra neq
  have hc (i j) : conj (d i)*conj (d j)=∑ l,(P.tensor i j l:ℂ)*conj (d l) := by
    simpa using congrArg conj (h.2 i j)
  have nz : d ≠ fun i => conj (d i) := fun eq => neq (congrFun eq j).symm
  have z := symmetric_table_characters_orthogonal (fun i j k => (P.tensor i j k:ℂ))
    (fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl) h.2 hc nz
  have pos : 0 < ∑ i,Complex.normSq (d i) := Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨0, Finset.mem_univ _,by simp [h.1]⟩
  simp only [dotProduct,Complex.mul_conj] at z
  exact pos.ne' (by exact_mod_cast z)

private theorem product_unit_average {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (pos : ∀ i,0<v i) (sum : ∑ i,v i=Fintype.card ι) :
    (∏ i,v i) ≤ 1 ∧ ((∏ i,v i)=1 → ∀ i,v i=1) := by
  have le i := Real.log_le_sub_one_of_pos (pos i)
  have logs := Real.log_prod (s:=Finset.univ) (fun i _ => (pos i).ne')
  have eq : ∑ i,(v i-1)=0 := by simp [Finset.sum_sub_distrib,sum]
  have bound : Real.log (∏ i,v i) ≤ 0 := by
    rw [logs,←eq]
    exact Finset.sum_le_sum (fun i _ => le i)
  refine ⟨by simpa using (Real.log_le_iff_le_exp (Finset.prod_pos fun i _ => pos i)).mp bound,?_⟩
  intro equal i
  have same : (∑ i,Real.log (v i))=∑ i,(v i-1) := by rw [←logs,equal,Real.log_one,eq]
  have hi := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp same i (Finset.mem_univ _)
  by_contra hn
  exact (Real.log_lt_sub_one_of_pos (pos i) hn).ne hi

/-- A character with no zero coordinate and squared dimension equal to the
rank has all coordinates equal to plus or minus one. This excludes a cubic
signed character with rational codegree four without a conductor calculation. -/
theorem IsCharacter.sq_eq_one_of_mass_four (h : P.IsCharacter d)
    (nonzero : ∀ i,d i≠0) (mass : ∑ i,d i^2=4) : ∀ i,d i^2=1 := by
  classical
  let K := adjoin ℚ (Set.range d)
  let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have finite : FiniteDimensional ℚ K := finiteDimensional_adjoin (fun z hz => by
    obtain ⟨i,rfl⟩ := hz
    exact (h.integral i).tower_top (A:=ℚ))
  let : NumberField K := { to_finiteDimensional := finite }
  have hm : ∑ i,x i^2=4 := by
    apply Subtype.ext
    calc
      _ = ∑ i,d i^2 := by simp [x]
      _ = 4 := mass
      _ = _ := (map_ofNat K.val.toRingHom 4).symm
  have mult (i j) : x i*x j=∑ l,(P.tensor i j l:K)*x l := by apply Subtype.ext; simpa [x] using h.2 i j
  have xu : x 0=1 := by apply Subtype.ext; simpa [x] using h.1
  let w := ∏ i,x i
  have wn : w≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ hz => nonzero i (congrArg Subtype.val hz))
  have wi : IsIntegral ℤ w := IsIntegral.prod _ (fun i _ => (isIntegral_algebraMap_iff (A:=K) (B:=ℂ)).mp (h.integral i))
  have average (φ : K →+* ℂ) :
      ‖φ w‖^2 ≤ 1 ∧ (‖φ w‖^2=1 → ∀ i,(φ (x i))^2=1) := by
    let y (i) := φ (x i)
    have hy : P.IsCharacter y := ⟨by simp [y,xu],fun i j => by simpa [y] using congrArg φ (mult i j)⟩
    let v (i) := (y i).re^2
    have pos i : 0<v i := sq_pos_of_ne_zero (by
      intro z
      have e := hy.real i
      rw [z,Complex.ofReal_zero] at e
      exact wn (Finset.prod_eq_zero (Finset.mem_univ i) (φ.injective (e.symm.trans φ.map_zero.symm))))
    have sum : ∑ i,v i=Fintype.card (Fin 4) := by
      apply Complex.ofReal_injective
      simpa only [v,Complex.ofReal_sum,Complex.ofReal_pow,hy.real,y,map_sum,map_pow,map_ofNat,
        Fintype.card_fin,Complex.ofReal_natCast,Nat.cast_ofNat,Complex.ofReal_ofNat] using congrArg φ hm
    have norm : ‖φ w‖^2=∏ i,v i := by
      rw [show φ w=∏ i,y i from map_prod _ _ _,norm_prod,←Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      rw [←hy.real i,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [norm]
    have am := product_unit_average v pos sum
    exact ⟨am.1,fun eq i => by
      have one := congrArg ((↑):ℝ→ℂ) (am.2 eq i)
      simpa only [v,Complex.ofReal_pow,Complex.ofReal_one,hy.real,y] using one⟩
  obtain ⟨n,np,root⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ wn wi
    (fun φ => by have le := (average φ).1; nlinarith only [le,norm_nonneg (φ w)])
  let φ := K.val.toRingHom
  have power : ‖φ w‖^n=1 := by rw [←norm_pow,←map_pow,root,map_one,norm_one]
  have one : ‖φ w‖=1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one np.ne').mp (by simpa using power)
  exact (average φ).2 (by rw [one];norm_num)

end CatLib.RankFour.Parameters
