/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:47:06 +08:00
-/
module

public import CatLib.Classification.RankFive.LevelFourFibers
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.TensorCategory.RankFiniteness.Transport

/-!
# Braiding structures on a fixed tensor category of level four

The labeled crossing parameter determines the entire braiding. Both signs
of a square root of each admissible braided class occur on the same
tensor category, by pulling back along the two labelings. The counts here
are counts of structures, before passing to equivalence classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionTable
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)

/-- The coefficient of the identity in the crossing of the labeled generator. -/
def crossing (b : BraidedCategory C) : ℂ := @bracket C _ _ e he b

theorem crossing_injective : Function.Injective (crossing e he) := by
  intro b c h
  refine braiding_ext_of_levels (pieri_of_table e he (by decide) (Iso.refl (e 1).rep)).cover b c ?_
  have u := @bracket_crossing C _ _ e he b
  have v := @bracket_crossing C _ _ e he c
  unfold crossing at h
  rw [h] at u
  exact u.trans v.symm

private theorem crossing_of_loop_eq {D : Type*} [Category* D] [FusionCategory ℂ D]
    [BraidedCategory D] (f : Weight 4 ≃ SimpleClass D) (hf : categoryTable ℂ f = table 4)
    (h : loop e he = loop f hf) :
    ∃ b : BraidedCategory C, crossing e he b = bracket f hf := by
  obtain ⟨E,m,l,w⟩ := (tensor_marked_iff e he f hf).mpr h
  let b := BraidedCategory.ofFullyFaithful E.functor
  let : E.functor.Braided := TensorCategory.braidedOfFullyFaithful E.functor
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨b,map_bracket e he f hf E.functor (w 1).some⟩

/-- A primitive twelfth root fixes a braid class, and its two square roots
are realized by the two choices of fundamental simple. -/
theorem crossing_exists (A : ℂ) (h : IsPrimitiveRoot (A ^ 2) 12)
    (w : loop e he = -(A ^ 2 + (A ^ 2)⁻¹)) :
    ∃ b : BraidedCategory C, crossing e he b = A := by
  obtain ⟨P,p⟩ := (braided_classification.exists_iff _).mp h
  let f := P.labels
  have hf := rule P.toRealization
  change bracket f hf ^ 2 = A ^ 2 at p
  have d : loop e he = loop f hf := by
    rw [w,loop_bracket_sq,p]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with a|a
  · exact (crossing_of_loop_eq e he f hf d).imp fun _ t => t.trans a
  · obtain ⟨b,hb⟩ := crossing_of_loop_eq e he (swap.trans f) (swap_rule f hf)
      (d.trans (loop_swap f hf).symm)
    exact ⟨b,by rw [hb,bracket_swap f hf,a,neg_neg]⟩

local notation "F" => BraidedRealization.forgetBraiding ℂ (RankFive.table_laws RankFive.Model.su2Level4)

/-- The classes whose tensor category has the required loop. -/
abbrev CompatibleClass :=
  {x : Quotient braidedRel // (F) x =
    tensor_classification.classesEquiv.symm ⟨loop e he,loop_sq e he⟩}

def phase (x : CompatibleClass e he) : ℂ := (braided_classification.classesEquiv x.val).val

theorem phase_loop (x : CompatibleClass e he) :
    loop e he = -(phase e he x + (phase e he x)⁻¹) := by
  have p := tensor_forget x.val
  rwa [x.property,Equiv.apply_symm_apply] at p

/-- Pass from a braiding on the fixed category to its braided equivalence class. -/
def classOfBraiding (b : BraidedCategory C) : CompatibleClass e he := by
  let := b
  let x := braided_classification.classesEquiv.symm ⟨crossing e he b ^ 2,square_primitive e he⟩
  refine ⟨x,tensor_classification.classesEquiv.injective (Subtype.ext ?_)⟩
  rw [tensor_forget]
  simp only [x,Equiv.apply_symm_apply]
  exact (loop_bracket_sq e he).symm

theorem phase_classOfBraiding (b : BraidedCategory C) :
    phase e he (classOfBraiding e he b) = crossing e he b ^ 2 := by
  simp only [phase,classOfBraiding,Equiv.apply_symm_apply]

theorem phase_injective : Function.Injective (phase e he) :=
  fun _ _ h => Subtype.ext (braided_classification.classesEquiv.injective (Subtype.ext h))

theorem classOfBraiding_eq_iff (b : BraidedCategory C) (x : CompatibleClass e he) :
    classOfBraiding e he b = x ↔ crossing e he b ^ 2 = phase e he x := by
  rw [← (phase_injective e he).eq_iff,phase_classOfBraiding]

/-- Each compatible braid class has exactly its two square-root lifts to
the fixed tensor category. -/
def braidingFiber (x : CompatibleClass e he) :
    {b : BraidedCategory C // classOfBraiding e he b = x} ≃ {z : ℂ // z ^ 2 = phase e he x} :=
  Equiv.ofBijective
    (fun b => ⟨crossing e he b.val,(classOfBraiding_eq_iff e he _ _).mp b.property⟩) (by
      refine ⟨fun _ _ h => Subtype.ext (crossing_injective e he (congrArg Subtype.val h)),?_⟩
      rintro ⟨z,hz⟩
      have hp : IsPrimitiveRoot (phase e he x) 12 :=
        (braided_classification.classesEquiv x.val).property
      obtain ⟨b,hb⟩ := crossing_exists e he z (hz.symm ▸ hp)
        (by rw [hz]; exact phase_loop e he x)
      exact ⟨⟨b,(classOfBraiding_eq_iff e he _ _).mpr (by rw [hb,hz])⟩,Subtype.ext hb⟩)

theorem card_braidingFiber (x : CompatibleClass e he) :
    Nat.card {b : BraidedCategory C // classOfBraiding e he b = x} = 2 :=
  (Nat.card_congr (braidingFiber e he x)).trans
    (Complex.natCard_pow_eq 2 ((braided_classification.classesEquiv x.val).property.ne_zero
      (by decide)))

/-- All braiding structures, indexed first by the underlying class and
then by a square root of its phase. -/
def braidings : BraidedCategory C ≃
    Σ x : CompatibleClass e he, {z : ℂ // z ^ 2 = phase e he x} :=
  (Equiv.sigmaFiberEquiv (classOfBraiding e he)).symm.trans
    (Equiv.sigmaCongrRight (braidingFiber e he))

include he in
theorem card_braidings : Nat.card (BraidedCategory C) = 4 := by
  classical
  have count : Nat.card (CompatibleClass e he) = 2 := card_braided_fiber _
  let : Finite (CompatibleClass e he) := (Nat.card_pos_iff.mp (by omega)).2
  let := Fintype.ofFinite (CompatibleClass e he)
  let : ∀ x : CompatibleClass e he, Finite {b // classOfBraiding e he b = x} := fun x =>
    (Nat.card_pos_iff.mp ((card_braidingFiber e he x).symm ▸ (by decide : 0 < 2))).2
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (classOfBraiding e he)).symm,Nat.card_sigma]
  simp only [card_braidingFiber,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card,count]

/-- Independently choose the two ribbon signs on every fixed braiding. -/
def ribbonChoices : RibbonChoices C ≃ BraidedCategory C × {s : ℂ // s ^ 2 = 1} :=
  (Equiv.sigmaCongrRight (β₂ := fun _ => {s : ℂ // s ^ 2 = 1})
    (fun _ : BraidedCategory C => ribbons e he)).trans (Equiv.sigmaEquivProd _ _)

include he in
theorem card_ribbonChoices : Nat.card (RibbonChoices C) = 8 := by
  rw [Nat.card_congr (ribbonChoices e he),Nat.card_prod,card_braidings e he,
    Complex.natCard_pow_eq 2 (by norm_num)]

end CatLib.SlTwo.LevelFour
