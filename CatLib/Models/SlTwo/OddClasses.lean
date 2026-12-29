/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:01:21 +08:00
-/
module

public import CatLib.Models.SlTwo.OddFactors
public import CatLib.FusionCategory.Witt.PropertySMixed

/-! # Witt and braided classes of the odd-level SU(2) rule

For every odd level at least three the two semion orientations vary
independently of the primitive braid parameter of the even part.
The exact number of classes is twice the totient of the shifted level.
All have infinite order.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.OddWitt
open CategoryTheory Witt LowRankPointed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : ℕ} (odd : k % 2 = 1) (pos : 3 ≤ k)
local notation "A" => EvenWitt.family odd pos

theorem value_injective : Function.Injective (value odd pos) := by
  intro x y e
  let a (z : Label k) : propertySSubgroup ℂ := ⟨_,((A).property z.1).mem⟩
  let b (z : Label k) : ↥(pointedSubgroup ℂ ⊔ isingSubgroup ℂ) :=
    ⟨_,(show pointedSubgroup ℂ ≤ pointedSubgroup ℂ ⊔ isingSubgroup ℂ from le_sup_left)
      (Two.value_pointed z.2)⟩
  have t : (a x,b x) = (a y,b y) :=
    AddSubgroup.add_injective_of_disjoint propertyS_disjoint_pointed_ising e
  exact Prod.ext (Subtype.ext (((A).equal x.1 y.1).mp
    (congrArg (fun z => z.1.val) t))) (Two.value_injective (congrArg (fun z => z.2.val) t))

theorem value_order (x : Label k) : addOrderOf (value odd pos x) = 0 := by
  rw [addOrderOf_eq_zero_iff]
  intro h
  obtain ⟨n,posn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  apply addOrderOf_eq_zero_iff.mp ((A).order x.1)
  have z : (8 : ℕ) • Two.value x.2 = 0 := by
    rw [← Two.value_order x.2,addOrderOf_nsmul_eq_zero]
  have r := congrArg ((8 : ℕ) • ·) e
  rw [smul_zero,← mul_smul,mul_comm,mul_smul,value,nsmul_add,
    z,add_zero] at r
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n*8,by omega,by rw [mul_smul];exact r⟩

variable {X Y : Model ℂ}

theorem classification : ClassifiesRule (table k) (model odd pos) where
  realizes := realizes odd pos
  anisotropic _ := anisotropic odd pos
  distinct := by
    intro x y h
    apply value_injective odd pos
    exact (model_class odd pos x).symm.trans (h.trans (model_class odd pos y))
  covers X h := by
    obtain ⟨x,e⟩ := exists_value odd pos h
    exact ⟨x,e.symm.trans (model_class odd pos x).symm⟩

theorem unique_value (h : Realizes k X) : ∃! x, value odd pos x = classOf X := by
  simpa only [model_class,eq_comm (a:=classOf X)] using
    (classification odd pos).unique_class h

/-- The canonical representative is the Deligne product of the chosen
primitive-root adjoint model and the chosen semion model. -/
theorem unique_model (h : Realizes k X) :
    ∃! x, Nonempty (LinearBraidedEquivalence ℂ (model odd pos x).C X.C) := by
  simpa only [← class_eq_iff_braided (X:=model odd pos _) (Y:=X)
    (anisotropic odd pos (realizes odd pos _)) (anisotropic odd pos h),model_class]
    using unique_value odd pos h

include odd pos in
theorem witt_eq_iff (h : Realizes k X) (g : Realizes k Y) :
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence ℂ X.C Y.C) :=
  (classification odd pos).witt_eq_iff h g

include odd pos in
theorem order (h : Realizes k X) : addOrderOf (classOf X) = 0 := by
  obtain ⟨x,e⟩ := exists_value odd pos h
  rw [← e,value_order]

abbrev index : {X // Realizes k X} → Label k := (classification odd pos).index

theorem index_spec (X : {X // Realizes k X}) :
    value odd pos (index odd pos X) = classOf X.val :=
  (model_class odd pos _).symm.trans ((classification odd pos).index_spec X).symm

theorem classified :
    ClassifiedBy (modelEquivalence (Realizes k)) (index odd pos) (fun _ => True) :=
  (classification odd pos).classified

def classes :
    Label k ≃ {x : WittGroup ℂ // ∃ X, Realizes k X ∧ classOf X = x} :=
  (classification odd pos).classes

theorem card_label (k : ℕ) : Nat.card (Label k) = 2 * (k+2).totient := by
  rw [Label,Nat.card_prod,Nat.card_fin,mul_comm,RootLabel,Complex.natCard_isPrimitiveRoot]

include odd pos in
theorem card_braided : Nat.card (Quotient (modelEquivalence (Realizes k))) = 2 * (k+2).totient :=
  (Nat.card_congr (classified odd pos).labelsEquiv).trans (card_label k)

include odd pos in
theorem card_witt :
    Nat.card {x : WittGroup ℂ // ∃ X, Realizes k X ∧ classOf X = x} = 2 * (k+2).totient :=
  (Nat.card_congr (classes odd pos).symm).trans (card_label k)

end CatLib.SlTwo.OddWitt
