/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:56:05 +08:00
-/
module

public import CatLib.Classification.RankFour.Signs
public import CatLib.FusionRing.Dimension.FPDimIntegrality
public import CatLib.FusionCategory.Sphericalization.DimensionSpan

/-! # The rational character complementary to a cubic rank-four character -/
@[expose] public section
noncomputable section
open IntermediateField Matrix
open scoped Classical Pointwise
namespace CatLib.RankFour.Parameters

/-- A character in the distinguished rank-four basis. The same equation
works for the ordinary and the signed fusion coefficients. -/
def IsCharacter (P : Parameters) {F : Type*} [Ring F] (d : Fin 4 → F) : Prop :=
  d 0=1 ∧ ∀ i j, d i*d j=∑ k,(P.tensor i j k:F)*d k

variable (P : Parameters)

/-- The entries of a character span their field over the rationals. -/
theorem character_field_span {d : Fin 4 → ℂ} (h : P.IsCharacter d) :
    (adjoin ℚ (Set.range d)).toSubalgebra.toSubmodule = Submodule.span ℚ (Set.range d) := by
  let V := Submodule.span ℚ (Set.range d)
  have mul : V*V ≤ V := by
    rw [show V=Submodule.span ℚ (Set.range d) from rfl,Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change d i*d j ∈ V
    rw [h.2 i j]
    exact V.sum_mem (fun l _ => by
      simpa [Algebra.smul_def] using V.smul_mem ((P.tensor i j l:ℤ):ℚ)
        (Submodule.subset_span (s := Set.range d) ⟨l,rfl⟩))
  let A : Subalgebra ℚ ℂ := {
    carrier := V
    add_mem' := V.add_mem
    zero_mem' := V.zero_mem
    one_mem' := Submodule.subset_span ⟨0,h.1⟩
    mul_mem' := fun hx hy => mul (Submodule.mul_mem_mul hx hy)
    algebraMap_mem' := fun q => by
      have one : (1:ℂ) ∈ V := Submodule.subset_span ⟨0,h.1⟩
      simpa [Algebra.smul_def] using V.smul_mem q one }
  let : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range d)
  let : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ V)
  let K := Algebra.IsAlgebraic.toIntermediateField A
  have eq : adjoin ℚ (Set.range d) = K := by
    apply le_antisymm
    · exact adjoin_le_iff.mpr (fun _ h => Submodule.subset_span h)
    · change V ≤ (adjoin ℚ (Set.range d)).toSubalgebra.toSubmodule
      exact Submodule.span_le.mpr (subset_adjoin ℚ _)
  rw [eq]
  rfl

private theorem swap (i j k) : P.tensor i j k=P.tensor i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private theorem unit_column (i k) : P.tensor i 0 k = if i=k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> rfl

set_option maxHeartbeats 700000 in
/-- A unital cubic character leaves a one-dimensional rational eigenspace.
Its normalized vector is an integer-valued character orthogonal to the cubic
row. Any rational vector orthogonal to that row belongs to this same line. -/
theorem rational_character_of_cubic {d : Fin 4 → ℂ} (h : P.IsCharacter d)
    (deg : Module.finrank ℚ (adjoin ℚ (Set.range d))=3) :
    ∃ r : Fin 4 → ℤ, P.IsCharacter r ∧ (∑ i,(r i:ℂ)*d i)=0 ∧
      ∀ v : Fin 4 → ℚ, (∑ i,(v i:ℂ)*d i)=0 → ∀ i, v i=v 0*r i := by
  let φ := Fintype.linearCombination ℚ d
  have dim : Module.finrank ℚ (LinearMap.ker φ)=1 := by
    have rk := φ.finrank_range_add_finrank_ker
    rw [show LinearMap.range φ=Submodule.span ℚ (Set.range d) from Fintype.range_linearCombination ℚ d,
      ←P.character_field_span h] at rk
    change Module.finrank ℚ (adjoin ℚ (Set.range d))+Module.finrank ℚ (LinearMap.ker φ)=_ at rk
    rw [deg] at rk
    have rk' : 3+Module.finrank ℚ (LinearMap.ker φ)=4 := by simpa using rk
    omega
  let W := LinearMap.ker φ
  let : Nontrivial W := Module.finrank_pos_iff.mp (show 0<Module.finrank ℚ W by rw [dim];decide)
  obtain ⟨b,bne⟩ := exists_ne (0:W)
  let M (i : Fin 4) := Matrix.of (P.tensor i)
  let A (i : Fin 4) := (M i).map (Int.castRingHom ℚ)
  have val (x : Fin 4→ℚ) : φ x = ∑ k,(x k:ℂ)*d k := by
    simp [φ,Fintype.linearCombination_apply,Algebra.smul_def]
  have action (i : Fin 4) (x : Fin 4→ℚ) : φ (A i *ᵥ x)=d i*φ x := by
    rw [val,val,Finset.mul_sum]
    simp only [Matrix.mulVec,dotProduct,A,M,Matrix.map_apply,Matrix.of_apply,
      Rat.cast_sum,Rat.cast_mul,Int.coe_castRingHom,Rat.cast_intCast,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (x j:ℂ) * ∑ k,(P.tensor i j k:ℂ)*d k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [P.swap i j l]
        ring
      _ = _ := by rw [←h.2];ring
  have stay (i : Fin 4) : A i *ᵥ (b:Fin 4→ℚ) ∈ W := by
    change φ _=0
    rw [action,show φ b=0 from b.property,mul_zero]
  choose q hq using fun i => exists_smul_eq_of_finrank_eq_one dim bne (⟨_,stay i⟩ : W)
  have eigen (i) : A i *ᵥ (b:Fin 4→ℚ) = q i • (b:Fin 4→ℚ) := congrArg Subtype.val (hq i).symm
  have entry (i) : (b:Fin 4→ℚ) i = q i * (b:Fin 4→ℚ) 0 := by
    simpa [A,M,Matrix.mulVec,dotProduct,P.unit_column,apply_ite] using congrFun (eigen i) 0
  have nz : (b:Fin 4→ℚ) 0≠0 := by
    intro z
    apply bne
    apply Subtype.ext
    funext i
    exact (entry i).trans (by rw [z,mul_zero];rfl)
  have bvec : (b:Fin 4→ℚ) ≠0 := fun e => bne (Subtype.ext e)
  have alg (i) : IsIntegral ℤ (q i) := by
    let : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a=b)
    refine ⟨(M i).charpoly,Matrix.charpoly_monic _,?_⟩
    rw [←Polynomial.aeval_def]
    apply (PositiveBasis.spectrum_integer_matrix (M i) (q i)).mp
    exact (mem_spectrum_iff_mulVec_eigen (A i) (q i)).mpr ⟨b,bvec,eigen i⟩
  choose r hr using fun i => IsIntegrallyClosed.isIntegral_iff.mp (alg i)
  change ∀ i, (r i:ℚ) = q i at hr
  have mr (i j) : (r i:ℚ)*r j=∑ k,(P.tensor i j k:ℚ)*r k := by
    apply mul_right_cancel₀ nz
    rw [Finset.sum_mul]
    simp only [mul_assoc,hr,←entry]
    exact (congrFun (eigen i) j).symm
  have ru : r 0=1 := by
    have z : (r 0:ℚ)*(b:Fin 4→ℚ) 0=1*(b:Fin 4→ℚ) 0 := by rw [hr,←entry,one_mul]
    exact_mod_cast mul_right_cancel₀ nz z
  have orth : (∑ i,(r i:ℂ)*d i)=0 := by
    have z := b.property
    change φ (b:Fin 4→ℚ)=0 at z
    rw [val] at z
    apply mul_right_cancel₀ (by exact_mod_cast nz : ((b:Fin 4→ℚ) 0:ℂ)≠0)
    rw [zero_mul,Finset.sum_mul]
    convert z using 1
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [entry i]
    push_cast
    rw [←hr]
    push_cast
    ring
  refine ⟨r,⟨ru,fun i j => by exact_mod_cast mr i j⟩,orth,?_⟩
  intro v hv i
  have vm : v ∈ W := by change φ v=0; rw [val];exact hv
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one dim bne (⟨v,vm⟩ : W)
  have co (j) : v j=c*(b:Fin 4→ℚ) j := congrFun (congrArg Subtype.val hc.symm) j
  rw [co i,co 0,entry i,hr]
  ring

end CatLib.RankFour.Parameters
