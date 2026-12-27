/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Homological/{HalfTwist,Representation}/Proofs.
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.Homology.Relative.KrammerCell
public import CatLib.BraidGroup.LawrenceKrammer.Homology.Leray.FreeRank
public import CatLib.BraidGroup.LawrenceKrammer.Homology.Transfer

/-! # The Lawrence–Krammer matrices of the disc action

The triangle over the first edge is a cyclic vector over the fraction field. Its
translates supply a basis in which the entire disc action agrees with the algebraic
representation. Faithfulness proves at once that the Artin presentation gives the
mapping class group and that the action on the original Laurent module is faithful.
-/

@[expose] public section

open Function TensorProduct CatLib.ArtinBraid CatLib.LawrenceKrammer
open scoped Matrix

namespace CatLib.DiscBraid

noncomputable section

/-- The group ring of the deck group. -/
abbrev DeckRing := MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))

variable (F : Type*) [Field F] [Algebra DeckRing F] [IsFractionRing DeckRing F]

/-- The scalar of a deck transformation in the fraction field. -/
def deckParameter (a : ℤ × ℤ) : Fˣ :=
  IsUnit.unit (show IsUnit (algebraMap DeckRing F
    (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd a))) from
      ((Group.isUnit _).map _).map _)

theorem deckParameter_independent :
    Injective (MvPolynomial.eval₂Hom (Int.castRingHom F)
      ![(deckParameter F (1,0) : F), (deckParameter F (0,1) : F)]) := by
  have e : MvPolynomial.eval₂Hom (Int.castRingHom F)
      ![(deckParameter F (1,0) : F), (deckParameter F (0,1) : F)] =
      (algebraMap DeckRing F).comp (MvPolynomial.eval₂Hom (Int.castRingHom DeckRing)
        ![MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
          MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))]) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; fin_cases i <;> simp [deckParameter]
  rw [e]
  exact (IsFractionRing.injective DeckRing F).comp eval₂Hom_of_injective

/-- Bigelow's matrix formula, including the empty basis for at most one puncture. -/
theorem coverHomologyRep_halfTwist (n : ℕ) :
    Module.Free DeckRing (coverHomology (standardPunctures n) 2) ∧
    Module.rank DeckRing (coverHomology (standardPunctures n) 2) = (n.choose 2 : Cardinal) ∧
    ∃ v : Module.Basis (Pair n) F (F ⊗[DeckRing] coverHomology (standardPunctures n) 2),
      ∀ i : Fin (n - 1), LinearMap.toMatrix v v
        ((coverHomologyRep (standardPunctures n) 2
          (QuotientGroup.mk (halfTwist n i))).val.baseChange F) =
        genMatrix (deckParameter F (1,0) : F) (deckParameter F (0,1) : F) n i := by
  obtain ⟨hfree,hrank⟩ := Leray.free_rank_coverHomology_standardPunctures n
  refine ⟨hfree, hrank, ?_⟩
  rcases Nat.lt_or_ge n 2 with h1|h2
  · exact exists_basis_toMatrix_halfTwist_eq_of_le_one 2 F (by omega) hrank
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨y,hy,h⟩ := LKCover.exists_krammerVector_standard F h2 (toDisc m) toDisc_generator
    exact exists_basis_toMatrix_halfTwist_eq (toDisc m) hrank toDisc_generator hy h

/-- Comparison of the representations on all braids. -/
theorem coverHomologyRep_toMatrix (m : ℕ) :
    ∃ v : Module.Basis (Pair (m+1)) F
        (F ⊗[DeckRing] coverHomology (standardPunctures (m+1)) 2),
      (Units.map (LinearMap.toMatrixAlgEquiv v).toAlgHom.toMonoidHom).comp
        ((coverHomologyRepBaseChange (standardPunctures (m+1)) 2 F).comp (toDisc m)) =
      rep (deckParameter F (1,0)) (deckParameter F (0,1)) (m+1) := by
  obtain ⟨_,_,v,hv⟩ := coverHomologyRep_halfTwist F (m+1)
  refine ⟨v,GroupOn.hom_ext fun i => Units.ext ?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,rep_σ_val]
  rw [toDisc_generator (m := m) i]
  exact hv i

theorem coverHomologyRep_comp_injective (m : ℕ) :
    Injective ((coverHomologyRep (standardPunctures (m+1)) 2).comp (toDisc m)) := by
  obtain ⟨v,hv⟩ := coverHomologyRep_toMatrix (FractionRing DeckRing) m
  have hi := rep_injective_of_eval₂Hom_injective _ _ (deckParameter_independent
    (FractionRing DeckRing)) (m+1)
  rw [← hv] at hi
  intro a b h
  apply hi
  simp only [MonoidHom.comp_apply,coverHomologyRepBaseChange] at *
  rw [h]

/-- The Artin group presents the mapping class group of the marked disc. -/
def artinEquivDisc (m : ℕ) :
    GroupOn (m+1) ≃* DiscBraidGroup (standardPunctures (m+1)) :=
  MulEquiv.ofBijective (toDisc m)
    ⟨fun _ _ h => coverHomologyRep_comp_injective m
      (congrArg (coverHomologyRep _ 2) h),toDisc_surjective m⟩

@[simp] theorem artinEquivDisc_generator {m : ℕ} (i : Fin m) :
    artinEquivDisc m (GroupOn.σ i) = QuotientGroup.mk (halfTwist (m+1) i) :=
  toDisc_generator i

/-- The action of the mapping class group on the second homology of the
Lawrence–Krammer cover is faithful for any nonempty set of marked points. -/
theorem coverHomologyRep_injective (P : Finset (Metric.ball (0 : ℂ) 1))
    (hP : P.Nonempty) : Injective (coverHomologyRep P 2) := by
  apply coverHomologyRep_injective_of_standard
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hP).ne'
  rw [hm]
  intro a b h
  obtain ⟨x,rfl⟩ := toDisc_surjective m a
  obtain ⟨y,rfl⟩ := toDisc_surjective m b
  exact congrArg _ (coverHomologyRep_comp_injective m h)

end
end CatLib.DiscBraid
