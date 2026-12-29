/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:40:02 +08:00
-/
module

public import CatLib.Models.SlTwo.LevelFour.Galois

/-!
# Tensor and braided recognition for the metaplectic rank-five rule

The Galois orbit of the recoupling category realizes both loop signs
and all primitive bracket roots. Recognition with a chosen generator
transports the interchange of spinors from those concrete models to any
categorification. Forgetting the generator preserves the loop and squares
the bracket parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 4096

/-- The seventh cyclotomic power reverses the loop sign. -/
theorem loop_seventh {A : ℂ} (hA : IsPrimitiveRoot A 24) :
    Bracket.loop (A ^ 7) = -Bracket.loop A := by
  have a : A ^ 12 = -1 := by
    have u : (A ^ 12) ^ 2 = 1 := by rw [← pow_mul]; exact hA.pow_eq_one
    exact (sq_eq_one_iff.mp u).resolve_left (fun h =>
      (show ¬24 ∣ 12 by decide) (hA.dvd_of_pow_eq_one 12 h))
  have b : (A ^ 7) ^ 2 = -(A ^ 2) := by
    rw [← pow_mul,show 7 * 2 = 12 + 2 by decide,pow_add,a,neg_one_mul]
  rw [Bracket.loop,Bracket.loop,inv_pow,inv_pow,b,inv_neg]
  ring

variable {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)
    (f : Weight 4 ≃ SimpleClass D) (hf : categoryTable ℂ f = table 4)

/-- The unmarked braid parameter is a primitive twelfth root. -/
theorem square_primitive [BraidedCategory C] : IsPrimitiveRoot (bracket e he ^ 2) 12 :=
  IsPrimitiveRoot.pow (by decide : 0 < 24) (bracket_primitive e he) (by decide)

/-- Every sign of the square root of three occurs by changing the scalar
action on a braided model. -/
theorem exists_aut_loop [BraidedCategory C] {a : ℂ} (ha : a ^ 2 = 3) :
    ∃ σ : ℂ ≃+* ℂ, σ (loop e he) = a := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans (loop_sq e he).symm) with h|h
  · exact ⟨RingEquiv.refl ℂ,h.symm⟩
  obtain ⟨σ,hσ⟩ := (bracket_primitive e he).exists_aut
    ((bracket_primitive e he).pow_of_coprime 7 (by decide))
  refine ⟨σ.toRingEquiv,?_⟩
  change σ (loop e he) = a
  rw [h,loop_bracket,← loop_seventh (bracket_primitive e he)]
  simp only [Bracket.loop,map_sub,map_neg,map_pow,map_inv₀,hσ]

include he hf in
/-- Given a reference braided realization, a scalar conjugate of it realizes
this tensor category with the specified numbering. -/
theorem tensor_model [BraidedCategory D] :
    ∃ σ : ℂ ≃+* ℂ, letI := FusionCategory.conjugate (C := D) σ
      ∃ (E : C ≌ D) (_ : E.functor.Monoidal), E.functor.Linear ℂ ∧
        ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨σ,hσ⟩ := exists_aut_loop f hf (loop_sq e he)
  have h := conjugate_rule f hf σ
  have a := (loop_conjugate f hf σ).trans hσ
  refine ⟨σ,?_⟩
  let := FusionCategory.conjugate (C := D) σ
  exact (tensor_marked_iff e he f h).mpr a.symm

private theorem loop_swap_of [BraidedCategory D]
    (u : loop (swap.trans f) (swap_rule f hf) = loop f hf) :
    loop (swap.trans e) (swap_rule e he) = loop e he := by
  obtain ⟨σ,E,m,l,w⟩ := tensor_model e he f hf
  have h := conjugate_rule f hf σ
  have a := loop_conjugate f hf σ
  have b := loop_conjugate (swap.trans f) (swap_rule f hf) σ
  have eq := b.trans ((congrArg σ u).trans a.symm)
  let := FusionCategory.conjugate (C := D) σ
  exact (map_loop _ (swap_rule e he) _ (swap_rule f h) E.functor (w 3).some).trans
    (eq.trans (map_loop e he f h E.functor (w 1).some).symm)

/-- Swapping the spinors leaves the tensor parameter unchanged, even when
no braiding was specified. -/
theorem loop_swap :
    loop (swap.trans e) (swap_rule e he) = loop e he := by
  let M := SU2.data 4
  apply loop_swap_of e he M.labels M.categoryTable_eq
  rw [loop_bracket,loop_bracket,recoupling_bracket_swap,recoupling_bracket]
  simp [Bracket.loop]

theorem loop_independent (g : Weight 4 ≃ SimpleClass C) (hg : categoryTable ℂ g = table 4) :
    loop g hg = loop e he := by
  rcases labels_eq_or_swap e he g hg with rfl|rfl
  · rfl
  · exact loop_swap e he

/-- The intrinsic diagram scalar classifies the underlying tensor categories. -/
theorem tensor_iff : IsTensorEquivalent ℂ C D ↔ loop e he = loop f hf := by
  rw [isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,m,a,l⟩
    let g := e.trans (SimpleClass.equivOfEquivalence E)
    have hg := (categoryTable_of_equivalence E e).trans he
    have u : loop e he = loop g hg :=
      map_loop e he g hg E.functor (SimpleClass.mapRepIso E.functor _).symm
    exact u.trans (loop_independent f hf g hg)
  · intro h
    obtain ⟨E,m,l,_⟩ := (tensor_marked_iff e he f hf).mpr h
    exact ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩

variable [BraidedCategory C] [BraidedCategory D]

include he hf in
/-- A braided realization likewise lies in the Galois orbit of any
reference braided model, with the specified matching of simple objects. -/
theorem braided_model :
    ∃ σ : ℂ ≃+* ℂ, letI := FusionCategory.conjugate (C := D) σ
      ∃ E : LinearBraidedEquivalence ℂ C D,
        ∀ i, Nonempty (E.equiv.functor.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨σ,hσ⟩ := (bracket_primitive f hf).exists_aut (bracket_primitive e he)
  have h := conjugate_rule f hf σ.toRingEquiv
  have a := (bracket_conjugate f hf σ.toRingEquiv).trans hσ
  refine ⟨σ.toRingEquiv,?_⟩
  let := FusionCategory.conjugate (C := D) σ.toRingEquiv
  exact (braided_marked_iff e he f h).mpr a.symm

private theorem bracket_swap_of
    (u : bracket (swap.trans f) (swap_rule f hf) = -bracket f hf) :
    bracket (swap.trans e) (swap_rule e he) = -bracket e he := by
  obtain ⟨σ,E,w⟩ := braided_model e he f hf
  have h := conjugate_rule f hf σ
  have a := bracket_conjugate f hf σ
  have b := bracket_conjugate (swap.trans f) (swap_rule f hf) σ
  have eq := b.trans ((congrArg σ u).trans ((map_neg σ _).trans (congrArg Neg.neg a.symm)))
  let := FusionCategory.conjugate (C := D) σ
  exact (map_bracket _ (swap_rule e he) _ (swap_rule f h) E.equiv.functor (w 3).some).trans
    (eq.trans (congrArg Neg.neg (map_bracket e he f h E.equiv.functor (w 1).some).symm))

/-- The spinor exchange negates the marked braiding parameter in every realization. -/
theorem bracket_swap :
    bracket (swap.trans e) (swap_rule e he) = -bracket e he := by
  let M := SU2.data 4
  apply bracket_swap_of e he M.labels M.categoryTable_eq
  rw [recoupling_bracket_swap,recoupling_bracket]

theorem square_independent (g : Weight 4 ≃ SimpleClass C) (hg : categoryTable ℂ g = table 4) :
    bracket g hg ^ 2 = bracket e he ^ 2 := by
  rcases labels_eq_or_swap e he g hg with rfl|rfl
  · rfl
  · rw [bracket_swap,neg_sq]

/-- Braided equivalence without a specified labelling. In the negative
case the equivalence sends weight one to weight three. -/
theorem braided_iff : IsBraidedEquivalent ℂ C D ↔ bracket e he ^ 2 = bracket f hf ^ 2 := by
  rw [isBraidedEquivalent_iff_nonempty]
  constructor
  · rintro ⟨E⟩
    let g := e.trans (SimpleClass.equivOfEquivalence E.equiv)
    have hg := (categoryTable_of_equivalence E.equiv e).trans he
    have u : bracket e he = bracket g hg :=
      map_bracket e he g hg E.equiv.functor (SimpleClass.mapRepIso E.equiv.functor _).symm
    rw [u,square_independent f hf g hg]
  · intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with a|a
    · exact ⟨((braided_marked_iff e he f hf).mpr a).choose⟩
    · rw [← bracket_swap] at a
      exact ⟨((braided_marked_iff e he _ (swap_rule f hf)).mpr a).choose⟩

end CatLib.SlTwo.LevelFour
