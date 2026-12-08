module

public import CatLib.Classification.RankThree.Quadratic.QuadraticField
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Integral traces and norms of the two quadratic embeddings -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree
open IntermediateField
open scoped Matrix
set_option backward.isDefEq.respectTransparency false

/-- The nonidentity embedding of a quadratic subfield may be chosen as a
complex automorphism. The sum and product formulas hold for every field element. -/
theorem quadratic_embedding_pair (L : IntermediateField ℚ ℂ) (degree : Module.finrank ℚ L = 2)
    {d : ℂ} (hd : d ∈ L) (irr : ¬ ∃ q : ℚ, (q : ℂ) = d) :
    ∃ τ : ℂ ≃+* ℂ, τ d ≠ d ∧ ∀ z : L,
      ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z := by
  classical
  let : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
  have alg : d ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨d,hd⟩ : L)).map L.val)
  obtain ⟨τ,move⟩ := exists_complex_aut_moving alg irr
  let f := τ.toRatAlgEquiv.toAlgHom.comp L.val
  have sep : f ≠ L.val := fun h => move (DFunLike.congr_fun h (⟨d,hd⟩ : L))
  let v : Fin 2 → (L →ₐ[ℚ] ℂ) := ![L.val,f]
  have inj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v,Ne.symm sep]
  have card : Fintype.card (Fin 2) = Fintype.card (L →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin,Fintype.card_eq_nat_card,←Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,degree]
  let σ := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨inj,card⟩)
  refine ⟨τ,move,fun z => ?_⟩
  constructor
  · change algebraMap ℚ ℂ (Algebra.trace ℚ L z) = _
    exact (trace_eq_sum_embeddings ℂ (x := z)).trans ((σ.sum_comp (fun f => f z)).symm.trans (Fin.sum_univ_two _))
  · change algebraMap ℚ ℂ (Algebra.norm ℚ z) = _
    exact (Algebra.norm_eq_prod_embeddings ℚ ℂ z).trans ((σ.prod_comp (fun f => f z)).symm.trans (Fin.prod_univ_two _))

/-- Both quadratic coefficients of an algebraic integer are rational integers. -/
theorem quadratic_trace_norm_integers (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {τ : ℂ ≃+* ℂ} (pair : ∀ z : L, ((Algebra.trace ℚ L z : ℚ) : ℂ) = (z : ℂ)+τ z ∧
      ((Algebra.norm ℚ z : ℚ) : ℂ) = (z : ℂ)*τ z)
    {x : ℂ} (hx : x ∈ L) (hi : IsIntegral ℤ x) :
    ∃ a b : ℤ, (a : ℂ) = x+τ x ∧ (b : ℂ) = x*τ x := by
  let z : L := ⟨x,hx⟩
  have int : IsIntegral ℤ z := (isIntegral_algebraMap_iff (B := ℂ)).mp hi
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) int)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ int)
  change (a : ℚ) = Algebra.trace ℚ L z at ha
  change (b : ℚ) = Algebra.norm ℚ z at hb
  refine ⟨a,b,?_,?_⟩
  · exact (show (a : ℂ) = ((Algebra.trace ℚ L z : ℚ) : ℂ) by exact_mod_cast ha).trans (pair z).1
  · exact (show (b : ℂ) = ((Algebra.norm ℚ z : ℚ) : ℂ) by exact_mod_cast hb).trans (pair z).2

end CatLib.RankThree
