/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:19:07 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenOrientations

/-! # Actual braiding and ribbon choices on the odd adjoint tensor product

For every odd level at least three the two choices are opposite to one
another. A tensor autoequivalence cannot interchange them. The criterion
for existence of a prescribed orientation uses only the tensor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory FusionTable SU2
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ} {C : Type*} [Category* C] [FusionCategory ℂ C]
    (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (e : Fin (ℓ/2+1) ≃ SimpleClass C) (h : categoryTable ℂ e = evenTable ℓ)

/-- The self-pairing loop in arbitrary universes. This only uses the tensor product. -/
def evenTensorLoop : ℂ :=
  evenLoop odd (evenModel ℓ (even_tensor_model odd pos e h).choose).toRealization

theorem evenTensorLoop_model (P : Realization.{1,0,0} ℂ (evenTable_laws ℓ)) :
    TensorCategory.IsTensorEquivalent ℂ C P.C ↔ evenTensorLoop odd pos e h = evenLoop odd P := by
  let Q := (evenModel ℓ (even_tensor_model odd pos e h).choose).toRealization
  have t : TensorCategory.IsTensorEquivalent ℂ C Q.C := (even_tensor_model odd pos e h).choose_spec
  exact Iff.trans ⟨fun u => t.symm.trans u, fun u => t.trans u⟩
    (even_tensor_iff odd Q.labels P.labels Q.table_eq P.table_eq)

theorem evenOrientation_spec (b : BraidedCategory C) :
    IsPrimitiveRoot (evenOrientation odd pos e h b) (ℓ+2) ∧
    evenTensorLoop odd pos e h =
      -evenOrientation odd pos e h b - (evenOrientation odd pos e h b)⁻¹ := by
  let := b
  let P := (evenModel ℓ (even_braided_model odd pos e h).choose).toBraidedRealization
  exact ⟨evenOrientation_primitive odd pos e h b,
    ((evenTensorLoop_model odd pos e h P.toRealization).mp
      (even_braided_model odd pos e h).choose_spec.isTensorEquivalent).trans (evenLoop_eq odd pos P)⟩

/-- Each compatible primitive parameter gives exactly one braiding. -/
theorem evenOrientation_existsUnique_iff (z : ℂ) :
    (∃! b, evenOrientation odd pos e h b = z) ↔
      IsPrimitiveRoot z (ℓ+2) ∧ evenTensorLoop odd pos e h = -z - z⁻¹ := by
  constructor
  · rintro ⟨b,rfl,_⟩
    exact evenOrientation_spec odd pos e h b
  · rintro ⟨hz,w⟩
    obtain ⟨P,t⟩ := ((even_braided_classes odd pos).exists_iff z).mp hz
    have u := (evenTensorLoop_model odd pos e h P.toRealization).mpr
      (w.trans (by rw [evenLoop_eq odd pos P,t]))
    obtain ⟨E,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C P.C).mp u
    have p := (evenOrientation_pull odd pos e h P.toRealization E P.braiding).trans t
    exact ⟨_,p,fun _ q => evenOrientation_injective odd pos e h (q.trans p.symm)⟩

def evenBraidingsEquiv :
    BraidedCategory C ≃ {z : ℂ // IsPrimitiveRoot z (ℓ+2) ∧ evenTensorLoop odd pos e h = -z - z⁻¹} :=
  Equiv.ofBijective (fun b => ⟨_,evenOrientation_spec odd pos e h b⟩) (by
    refine ⟨fun _ _ t => evenOrientation_injective odd pos e h (congrArg Subtype.val t),?_⟩
    rintro ⟨z,w⟩
    obtain ⟨b,t,_⟩ := (evenOrientation_existsUnique_iff odd pos e h z).mpr w
    exact ⟨b,Subtype.ext t⟩)

include odd pos h

/-- Even for a tensor autoequivalence with unrestricted tensorator, braided
equivalence means that the two braidings are equal as structures. -/
theorem even_braided_equiv_iff_eq (b c : BraidedCategory C) :
    @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b c ↔ b = c :=
  (@evenOrientation_iff ℓ C C _ _ _ _ odd pos e h e h b c).trans
    (evenOrientation_injective odd pos e h).eq_iff

theorem even_exists_braiding : Nonempty (BraidedCategory C) := by
  obtain ⟨σ,t⟩ := even_tensor_model odd pos e h
  obtain ⟨E,m,_,_⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C (evenModel ℓ σ).C).mp t
  exact ⟨BraidingTransport.along E (evenModel ℓ σ).braiding⟩

theorem even_braiding_ne_reverse (b : BraidedCategory C) : b ≠ @reverseBraiding C _ _ b := by
  intro p
  exact Complex.primitive_ne_inv (by omega) (evenOrientation_primitive odd pos e h b)
    ((congrArg (evenOrientation odd pos e h) p).trans (evenOrientation_reverse odd pos e h b))

theorem even_not_braided_reverse [b : BraidedCategory C] :
    ¬ @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b (reverseBraiding C) :=
  (even_braided_equiv_iff_eq odd pos e h b _).not.mpr (even_braiding_ne_reverse odd pos e h b)

theorem even_braiding_cases (b c : BraidedCategory C) : c = b ∨ c = @reverseBraiding C _ _ b := by
  have refl : TensorCategory.IsTensorEquivalent ℂ C C :=
    (TensorCategory.isTensorEquivalent_iff ℂ C C).mpr ⟨CategoryTheory.Equivalence.refl,
      inferInstanceAs (𝟭 C).Monoidal, inferInstanceAs (𝟭 C).Additive, inferInstanceAs ((𝟭 C).Linear ℂ)⟩
  have s := (@evenOrientation_forget_iff ℓ C C _ _ _ _ odd pos e h e h c b).mp refl
  rw [← evenOrientation_reverse odd pos e h b] at s
  exact s.imp (fun p => evenOrientation_injective odd pos e h p)
    (fun p => evenOrientation_injective odd pos e h p)

theorem even_card_braidings : Nat.card (BraidedCategory C) = 2 := by
  obtain ⟨b⟩ := even_exists_braiding odd pos e h
  exact Nat.card_eq_two_iff.mpr ⟨b,@reverseBraiding C _ _ b,even_braiding_ne_reverse odd pos e h b,
    Set.eq_univ_of_forall fun c => by simpa using even_braiding_cases odd pos e h b c⟩

def evenRibbonChoicesEquiv : RibbonChoices C ≃ BraidedCategory C := by
  let := even_unique_pivot odd e h
  letI : ∀ b : BraidedCategory C, letI := b; Unique (RibbonStructure C) :=
    fun b => letI := b; @uniqueOfSubsingleton _ (RibbonStructure.subsingleton_of_unique_pivot C)
      (even_unique_ribbon odd pos e h).exists.choose
  exact Equiv.sigmaUnique _ _

theorem even_card_ribbonChoices : Nat.card (RibbonChoices C) = 2 :=
  (Nat.card_congr (evenRibbonChoicesEquiv odd pos e h)).trans (even_card_braidings odd pos e h)

end CatLib.SlTwo
