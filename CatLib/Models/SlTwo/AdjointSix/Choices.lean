/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:38:14 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Classification
public import CatLib.FusionCategory.Grothendieck.RealizationChoices
public import CatLib.Modular.ReverseRibbonData

/-! # Braidings and ribbons on a fixed level-six tensor category

The twist of the chosen generator distinguishes the two actual braidings.
The two orientations are related by a tensor autoequivalence swapping
the non-invertible simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)

/-- The orientation with respect to a fixed generator. -/
def orientation (b : BraidedCategory C) : ℂ :=
  letI := b
  twistScalar ℂ (uniqueRibbon e h).default (e 2)

theorem orientation_eq [b : BraidedCategory C] (r : RibbonStructure C) :
    orientation e h b = twistScalar ℂ r (e 2) := by
  have := pivot e h
  exact congrArg (fun s => twistScalar ℂ s (e 2))
    ((RibbonStructure.subsingleton_of_unique_pivot C).elim _ _)

theorem orientation_sq (b : BraidedCategory C) : orientation e h b ^ 2 = -1 :=
  letI := b
  (twists e h (uniqueRibbon e h).default).2.2.1

theorem orientation_reverse (b : BraidedCategory C) :
    orientation e h (@reverseBraiding C _ _ b) = -orientation e h b := by
  let := b
  let r := (uniqueRibbon e h).default
  have eq := reverseRibbon_twist_over ℂ r (e 2)
  let t := r.reverse
  let := reverseBraiding C
  refine (orientation_eq e h t).trans (eq.trans ?_)
  apply inv_eq_of_mul_eq_one_right
  change orientation e h b * -orientation e h b = 1
  rw [mul_neg,← sq,orientation_sq,neg_neg]

theorem orientation_injective : Function.Injective (orientation e h) := by
  intro b c w
  obtain ⟨P⟩ := frame e h
  apply Eq.symm
  refine (P.dichotomy h b c).resolve_right ?_
  intro q
  rw [q,orientation_reverse] at w
  have p : orientation e h b = 0 := by linear_combination w / 2
  have t := orientation_sq e h b
  rw [p] at t
  norm_num at t

theorem orientation_exists_iff (z : ℂ) :
    (∃! b : BraidedCategory C, orientation e h b = z) ↔ z ^ 2 = -1 := by
  constructor
  · rintro ⟨b,rfl,-⟩; exact orientation_sq e h b
  · intro p
    obtain ⟨b⟩ := exists_braiding e h
    have s : ∃ c, orientation e h c = z := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (p.trans (orientation_sq e h b).symm) with w|w
      · exact ⟨b,w.symm⟩
      exact ⟨_,(orientation_reverse e h b).trans w.symm⟩
    obtain ⟨c,u⟩ := s
    exact ⟨c,u,fun d v => orientation_injective e h (v.trans u.symm)⟩

def braidingsEquiv : BraidedCategory C ≃ {z : ℂ // z^2 = -1} :=
  Equiv.ofBijective (fun b => ⟨orientation e h b,orientation_sq e h b⟩)
    ⟨fun _ _ p => orientation_injective e h (congrArg Subtype.val p),by
      rintro ⟨z,p⟩
      obtain ⟨b,w,-⟩ := (orientation_exists_iff e h z).mpr p
      exact ⟨b,Subtype.ext w⟩⟩

include h

theorem card_braidings : Nat.card (BraidedCategory C) = 2 := by
  obtain ⟨P⟩ := frame e h
  obtain ⟨b⟩ := exists_braiding e h
  exact Nat.card_eq_two_iff.mpr ⟨b,@reverseBraiding C _ _ b,Ne.symm (P.reverse_ne h b),
    Set.eq_univ_of_forall fun c => by simpa using P.dichotomy h b c⟩

theorem card_ribbon [BraidedCategory C] : Nat.card (RibbonStructure C) = 1 := by
  let := uniqueRibbon e h
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

def ribbonChoicesEquiv : RibbonChoices C ≃ BraidedCategory C := by
  let : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun _ => uniqueRibbon e h
  exact Equiv.sigmaUnique _ _

theorem card_ribbonChoices : Nat.card (RibbonChoices C) = 2 :=
  (Nat.card_congr (ribbonChoicesEquiv e h)).trans (card_braidings e h)

theorem reverse_swap [b : BraidedCategory C] :
    @Matches C C _ _ _ _ e (swap.trans e) b (reverseBraiding C) := by
  let r := (uniqueRibbon e h).default
  have root := orientation_eq e h r
  let s := r.reverse
  let c := reverseBraiding C
  refine (@marked_iff C C _ _ _ _ e h (swap.trans e) (swapped e h) b c r s).mpr
    ⟨parameter_independent e h _ (swapped e h),?_⟩
  have u : twistScalar ℂ s (e 3) = -twistScalar ℂ s (e 2) := (twists e h s).2.2.2
  exact root.symm.trans (by
    change orientation e h b = twistScalar ℂ s (e 3)
    rw [u,← orientation_eq e h s]
    rw [orientation_reverse,neg_neg])

theorem self_reverse [b : BraidedCategory C] :
    @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b (reverseBraiding C) :=
  (@braided_iff C C _ _ _ _ e h e h b (reverseBraiding C)).mpr rfl

end CatLib.RankFour.AdjointSix
