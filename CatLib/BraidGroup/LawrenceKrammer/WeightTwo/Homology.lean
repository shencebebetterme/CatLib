/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/LawrenceKrammer/HomologicalEquiv
and BraidRep/Homological/GenericVerma/Proofs.
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.Homology.Comparison
public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.TensorAction
public import Mathlib.RingTheory.TensorProduct.Free

/-! # The homology of the Lawrence–Krammer cover and the quantum highest weight space

Changing scalars by Q ↦ s⁻² and T ↦ −q² gives an isomorphism of representations
over the original field. In our normalization no scalar twist is required.
-/

@[expose] public section
noncomputable section

open TensorProduct Function CatLib.ArtinBraid CatLib.LawrenceKrammer
open scoped Matrix

namespace CatLib.DiscBraid

/-- Extend the homological matrix formula along any injective specialization. -/
theorem basis_specialization {F : Type*} [Field F] (a b : Fˣ)
    (hinj : Injective (laurentEval a b)) (n : ℕ) :
    letI : Algebra DeckRing F := (laurentEval a b).toAlgebra
    ∃ v : Module.Basis (Pair n) F (F ⊗[DeckRing] coverHomology (standardPunctures n) 2),
      ∀ i : Fin (n-1), LinearMap.toMatrix v v
        ((coverHomologyRep (standardPunctures n) 2
          (QuotientGroup.mk (halfTwist n i))).val.baseChange F) =
        genMatrix (a : F) (b : F) n i := by
  let : Algebra DeckRing F := (laurentEval a b).toAlgebra
  let K := FractionRing DeckRing
  let ψ : K →+* F := IsFractionRing.lift hinj
  let : Algebra K F := ψ.toAlgebra
  have : IsScalarTower DeckRing K F :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hinj x).symm
  let H := coverHomology (standardPunctures n) 2
  let e := AlgebraTensorModule.cancelBaseChange DeckRing K F F H
  obtain ⟨_,_,v,hv⟩ := coverHomologyRep_halfTwist K n
  refine ⟨(Algebra.TensorProduct.basis F v).map e, fun i => ?_⟩
  let g := (coverHomologyRep (standardPunctures n) 2
    (QuotientGroup.mk (halfTwist n i))).val
  have he : ∀ z, e (((g.baseChange K).baseChange F) z) = g.baseChange F (e z) := by
    intro z
    exact (LinearMap.congr_fun
      (AlgebraTensorModule.lTensor_comp_cancelBaseChange DeckRing K F (M := F) g) z).symm
  have h : LinearMap.toMatrix ((Algebra.TensorProduct.basis F v).map e) ((Algebra.TensorProduct.basis F v).map e) (g.baseChange F) =
      LinearMap.toMatrix (Algebra.TensorProduct.basis F v) (Algebra.TensorProduct.basis F v) ((g.baseChange K).baseChange F) := by
    ext x y
    simp [LinearMap.toMatrix_apply, ← he]
  have hbc : LinearMap.toMatrix (Algebra.TensorProduct.basis F v) (Algebra.TensorProduct.basis F v) ((g.baseChange K).baseChange F) =
      (LinearMap.toMatrix v v (g.baseChange K)).map (algebraMap K F) :=
    LinearMap.toMatrix_baseChange F (g.baseChange K) v v
  rw [h, hbc]
  unfold g
  rw [hv i,genMatrix_map]
  simp only [deckParameter,IsUnit.unit_spec, ← IsScalarTower.algebraMap_apply]
  simp [RingHom.algebraMap_toAlgebra,MonoidAlgebra.of_apply,laurentEval_fst,laurentEval_snd]

/-- Intertwiner to the algebraic representation over an arbitrary faithful
specialization of the deck ring. -/
theorem specialized_intertwiner {F : Type*} [Field F] (a b : Fˣ)
    (hinj : Injective (laurentEval a b)) (m : ℕ) :
    letI : Algebra DeckRing F := (laurentEval a b).toAlgebra
    ∃ v : F ⊗[DeckRing] coverHomology (standardPunctures (m+1)) 2 ≃ₗ[F] (Pair (m+1) → F),
      ∀ (g : GroupOn (m+1)) x,
        v (((coverHomologyRep _ 2 (toDisc m g)).val.baseChange F) x) =
          (rep a b (m+1) g).val *ᵥ (v x) := by
  let : Algebra DeckRing F := (laurentEval a b).toAlgebra
  obtain ⟨v,hv⟩ := basis_specialization a b hinj (m+1)
  have h : (Units.map (LinearMap.toMatrixAlgEquiv v).toAlgHom.toMonoidHom).comp
        ((coverHomologyRepBaseChange (standardPunctures (m+1)) 2 F).comp (toDisc m)) =
      rep a b (m+1) := by
    refine GroupOn.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,rep_σ_val,toDisc_generator (m := m) i]
    exact hv i
  refine ⟨v.equivFun,fun g x => ?_⟩
  rw [← h]
  exact (LinearMap.toMatrix_mulVec_repr v v _ x).symm

end CatLib.DiscBraid

namespace CatLib.LawrenceKrammer.WeightTwo

open CatLib.DiscBraid CatLib.QuantumSL2 CatLib.QuantumSL2.Verma
variable {k : Type*} [Field k] [CharZero k] {q s : kˣ}

/-- The actual disc homology and the degree-two highest weight space of the Verma
tensor power are isomorphic as braid representations, for generic parameters. -/
theorem homology_equiv_highestWeight (hind : AlgebraicIndependent ℚ ![(q : k),(s : k)]) (m : ℕ) :
    letI : Algebra DeckRing k := (laurentEval (s⁻¹ ^ 2) (-q ^ 2)).toAlgebra
    ∃ e : k ⊗[DeckRing] coverHomology (standardPunctures (m+1)) 2 ≃ₗ[k] tensorHighest q s (m+1),
      ∀ (g : GroupOn (m+1)) x,
        e (((coverHomologyRep _ 2 (toDisc m g)).val.baseChange k) x) =
          (tensorBraid (denominator_ne hind) (raiseTwoCoeff_ne_zero hind) (m+1) g).val (e x) := by
  let : Algebra DeckRing k := (laurentEval (s⁻¹ ^ 2) (-q ^ 2)).toAlgebra
  have hi := laurentEval_quantum_injective q s (hind.restrictScalars (R := ℤ) Rat.intCast_injective)
  obtain ⟨v,hv⟩ := specialized_intertwiner _ _ hi m
  refine ⟨v.trans (pairEquiv (denominator_ne hind) (raiseTwoCoeff_ne_zero hind) _),fun g x => ?_⟩
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hv,pairEquiv_intertwines]

end CatLib.LawrenceKrammer.WeightTwo
end
