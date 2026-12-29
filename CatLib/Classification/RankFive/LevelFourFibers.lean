/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:18:16 +08:00
-/
module

public import CatLib.Classification.RankFive.LevelFourRibbon
public import CatLib.Classification.Modular.RuleClasses
public import CatLib.FusionCategory.Grothendieck.ForgetRealization
public import CatLib.FusionCategory.Dimension.PositiveRibbon
public import CatLib.NumberTheory.ReciprocalPair

/-!
# Forgetful fibers in the level-four classification

Each fixed braided category admits exactly two ribbon structures, distinguished
by spinor sign, with precisely one positive choice. The braid classes over a
fixed tensor class are distinguished by a primitive root or its inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.LevelFour
open CategoryTheory MonoidalCategory FusionTable FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {C D : Type*}
    [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    (e : Weight 4 ≃ SimpleClass C) (he : categoryTable ℂ e = table 4)
    (f : Weight 4 ≃ SimpleClass D) (hf : categoryTable ℂ f = table 4)

/-- A ribbon on a reference model gives the same sign on any other
braided realization, even if their bracket roots differ. -/
theorem transport_sign (r : RibbonStructure D) :
    ∃ s : RibbonStructure C, ribbonSign e he s = ribbonSign f hf r := by
  obtain ⟨σ,E,w⟩ := braided_model e he f hf
  have h := conjugate_rule f hf σ
  have t := ribbonSign_conjugate f hf r σ
  let := FusionCategory.conjugate (C := D) σ
  let s := r.pullback E.equiv.functor
  have u := (RibbonStructure.map_at_simple_iff s r E (w 1).some).mp
    (r.map_pullback E.equiv.functor _)
  have b := map_bracket e he f h E.equiv.functor (w 1).some
  exact ⟨s,(congrArg₂ (· / ·) u (congrArg (· ^ 3) b)).trans t⟩

theorem exists_sign (s : ℂ) (hs : s ^ 2 = 1) :
    ∃ r : RibbonStructure C, ribbonSign e he r = s := by
  let P := signedModel s hs
  obtain ⟨r,w⟩ := transport_sign e he P.labels (rule P.toRealization) P.ribbon
  exact ⟨r,w.trans (congrArg Prod.snd (signedModel_invariant s hs))⟩

theorem sign_injective : Function.Injective (ribbonSign e he) := by
  intro r t h
  apply RibbonStructure.ext_of_levels r t
    (pieri_of_table e he (by decide) (Iso.refl (e 1).rep)).cover
  have a : twistScalar ℂ r (e 1) = twistScalar ℂ t (e 1) :=
    (div_left_inj' (pow_ne_zero 3 ((bracket_primitive e he).ne_zero (by decide)))).mp h
  exact (twistScalar_smul_id ℂ r _).symm.trans
    ((congrArg (· • 𝟙 (e 1).rep) a).trans (twistScalar_smul_id ℂ t _))

/-- On a fixed category the two choices are literally distinct structures. -/
def ribbons : RibbonStructure C ≃ {s : ℂ // s ^ 2 = 1} :=
  Equiv.ofBijective (fun r => ⟨ribbonSign e he r,ribbonSign_sq e he r⟩)
    ⟨fun _ _ h => sign_injective e he (congrArg Subtype.val h),fun s => by
      obtain ⟨r,w⟩ := exists_sign e he s.val s.property
      exact ⟨r,Subtype.ext w⟩⟩

include he in
theorem card_ribbons : Nat.card (RibbonStructure C) = 2 :=
  (Nat.card_congr (ribbons e he)).trans (Complex.natCard_pow_eq 2 (by norm_num))

/-- Positivity is a single scalar condition. A positive loop requires
negative parity, and a negative loop requires positive parity. -/
theorem positive_iff (r : RibbonStructure C) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    PositiveRibbon r ↔ -(ribbonSign e he r * loop e he) = (Real.sqrt 3 : ℂ) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  let := SimpleClass.fintype ℂ C
  have dim (t : RibbonStructure C) (p : PositiveRibbon t) :
      -(ribbonSign e he t * loop e he) = (Real.sqrt 3 : ℂ) := by
    rw [← ribbon_dimension,← ribbonTrace_id_eq_pivotalDimension,p.dimension (e 1).rep,
      ← categoryTable_fpDim ℂ e,he,fpDim_eq,SU2.Four.fundamental]
  refine ⟨dim r,fun h => ?_⟩
  obtain ⟨t,p⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
      ((weaklyIntegral_iff ℂ e he).mpr (by decide)))
  have nz : loop e he ≠ 0 := fun z => by have a := loop_sq e he; rw [z] at a; norm_num at a
  have eq := sign_injective e he (mul_right_cancel₀ nz (neg_injective (h.trans (dim t p).symm)))
  exact eq.symm ▸ p

local notation "H" => RankFive.table_laws RankFive.Model.su2Level4

theorem nondegenerate_ribbon (P : BraidedRealization.Nondegenerate.{1,0} H) :
    Nonempty (RibbonStructure P.val.C) :=
  ⟨(ribbons P.val.labels (rule P.val.toRealization)).symm ⟨1,one_pow _⟩⟩

theorem card_nondegenerate :
    Nat.card (Quotient (BraidedRealization.nondegenerateSetoid.{1,0} H)) = 4 :=
  (Nat.card_congr (BraidedRealization.nondegenerateClassesEquiv H
    (fun P => nondegenerate P.labels (rule P.toRealization)))).trans card_braided

theorem card_modular :
    Nat.card (Quotient (RibbonRealization.modularSetoid.{1,0} H)) = 8 :=
  (Nat.card_congr (RibbonRealization.modularClassesEquiv H
    (fun P => (prime P.labels (rule P.toRealization) P.ribbon).1))).trans card_ribbon

local notation "F" => BraidedRealization.forgetBraiding ℂ (H)
local notation "G" => RibbonRealization.forgetRibbon ℂ (H)

theorem tensor_forget (x : Quotient braidedRel) :
    (tensor_classification.classesEquiv ((F) x)).val =
      -((braided_classification.classesEquiv x).val +
        (braided_classification.classesEquiv x).val⁻¹) := by
  induction x using Quotient.inductionOn with
  | _ P =>
    change loop P.labels (rule P.toRealization) = -((bracket P.labels (rule P.toRealization)) ^ 2 +
      ((bracket P.labels (rule P.toRealization)) ^ 2)⁻¹)
    rw [loop_bracket,Bracket.loop,inv_pow]
    ring

theorem ribbon_forget (x : Quotient ribbonRel) :
    (G) x = (ribbonClassesEquiv x).1 := by
  induction x using Quotient.inductionOn with
  | _ P => rw [ribbonClassesEquiv_mk]; rfl

/-- Over a given braided class, forgetting the twist leaves exactly two choices. -/
def ribbonFiberEquiv (x : Quotient braidedRel) :
    {y : Quotient ribbonRel // (G) y = x} ≃ {s : ℂ // s ^ 2 = 1} :=
  (ribbonClassesEquiv.subtypeEquiv (q := fun z => z.1 = x)
    (fun y => by rw [ribbon_forget])).trans
      ((Equiv.prodSubtypeFstEquivSubtypeProd (p := (· = x))).trans
        (Equiv.uniqueProd {s : ℂ // s ^ 2 = 1} {a // a = x}))

theorem card_ribbon_fiber (x : Quotient braidedRel) :
    Nat.card {y : Quotient ribbonRel // (G) y = x} = 2 :=
  (Nat.card_congr (ribbonFiberEquiv x)).trans (Complex.natCard_pow_eq 2 (by norm_num))

/-- The bracket square and its inverse specify the two braid classes over a
given tensor class. -/
theorem same_tensor (x y : Quotient braidedRel) :
    (F) x = (F) y ↔ (braided_classification.classesEquiv x).val =
      (braided_classification.classesEquiv y).val ∨ (braided_classification.classesEquiv x).val =
      (braided_classification.classesEquiv y).val⁻¹ := by
  rw [← tensor_classification.classesEquiv.injective.eq_iff,Subtype.ext_iff,
    tensor_forget,tensor_forget,neg_inj]
  exact add_inv_eq_add_inv_iff
    ((braided_classification.classesEquiv x).property.ne_zero (by decide))
    ((braided_classification.classesEquiv y).property.ne_zero (by decide))

theorem forget_surjective : Function.Surjective ((F) : Quotient braidedRel → Quotient tensorRel) := by
  intro x
  obtain ⟨P,rfl⟩ := Quotient.exists_rep x
  obtain ⟨σ,h⟩ := exists_aut_loop standard.labels (rule standard.toRealization)
    (loop_sq P.labels (rule P))
  exact ⟨Quotient.mk _ (standard.toBraidedRealization.conjugate σ),
    (tensor_classification.classOf_eq_iff (standard.toRealization.conjugate σ) P).mpr
      ((tensorInvariant_conjugate standard.toRealization σ).trans h)⟩

theorem card_braided_fiber (x : Quotient tensorRel) :
    Nat.card {y : Quotient braidedRel // (F) y = x} = 2 := by
  classical
  obtain ⟨y,rfl⟩ := forget_surjective x
  let a := braided_classification.classesEquiv y
  let b : {z : ℂ // IsPrimitiveRoot z 12} := ⟨a.val⁻¹,a.property.inv⟩
  have ne : a ≠ b := by
    intro h
    have e : a.val = a.val⁻¹ := congrArg Subtype.val h
    exact a.property.pow_ne_one_of_pos_of_lt (show (2 : ℕ) ≠ 0 by decide) (by decide)
      (by rw [sq]; exact (congrArg (a.val * ·) e).trans (mul_inv_cancel₀
        (a.property.ne_zero (by decide))))
  let pair : Finset {z : ℂ // IsPrimitiveRoot z 12} := {a,b}
  let e : {u : Quotient braidedRel // (F) u = (F) y} ≃ pair :=
    braided_classification.classesEquiv.subtypeEquiv (fun u => by
      rw [same_tensor,Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff,Subtype.ext_iff])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_pair ne]

end CatLib.SlTwo.LevelFour
