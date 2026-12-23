/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:48:41 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Inflation
public import CatLib.FusionCategory.Grothendieck.RulesEquiv
public import CatLib.GroupTheory.ElementaryNormal

/-! # Solvability of a finite group is determined by its representation rules

A minimal normal subgroup of a nontrivial solvable group has prime-power
order. Transfer the representations of the quotient to a full subcategory
on the other side. The common kernel there has the same order, and the
quotient has the same representation rules. Induct on the quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionRulesEquiv
open CategoryTheory FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 900000
universe u
variable {k G H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
  [Group H] [Finite H]
local instance {A : Type u} [Group A] [Finite A] : NeZero (Nat.card A : k) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
variable (e : FusionRulesEquiv k (FDRep k G) (FDRep k H))
include e

theorem group_card : Nat.card G = Nat.card H := by
  have a := e.globalFPDim
  rw [FiniteGroupRepresentations.globalFPDim,FiniteGroupRepresentations.globalFPDim] at a
  exact_mod_cast a

/-- Normal kernels transfer with their orders and the full quotient rules. -/
theorem quotient (N : Subgroup H) [N.Normal] :
    ∃ (K : Subgroup G) (_ : K.Normal), Nat.card K = Nat.card N ∧
      Nonempty (FusionRulesEquiv k (FDRep k (G ⧸ K)) (FDRep k (H ⧸ N))) := by
  let := SimpleClass.fintype k (FDRep k G)
  let := SimpleClass.fintype k (FDRep k H)
  obtain ⟨K,n,h⟩ := exists_inflated (e.pull (inflated k N))
  let d := e.restrict (inflated k K) (inflated k N) h.symm
  let f := ((ofImage k (inflate k K) (inflateFullyFaithful k K)).trans d).trans
    (ofImage k (inflate k N) (inflateFullyFaithful k N)).symm
  refine ⟨K,n,?_,⟨f⟩⟩
  have c := e.group_card
  rw [K.card_eq_card_quotient_mul_card_subgroup,N.card_eq_card_quotient_mul_card_subgroup,
    f.group_card] at c
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos c

theorem solvable_group [Group.IsSolvable H] : Group.IsSolvable G := by
  generalize hn : Nat.card H = n
  induction n using Nat.strong_induction_on generalizing G H with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial G
    · exact Group.isSolvable_of_comm (fun _ _ => Subsingleton.elim _ _)
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp
      (e.group_card ▸ (Finite.one_lt_card (α := G)))
    let : Group.IsSolvable (⊤ : Subgroup H) :=
      @Group.isSolvable_of_isSolvable_injective _ _ _ _ _ (⊤ : Subgroup H).subtype_injective ‹Group.IsSolvable H›
    obtain ⟨N,p,n,ne,_,_,hp,_,exp⟩ := exists_minimal_normal_elementary
      (⊤ : Subgroup H) top_ne_bot
    let : Fact p.Prime := ⟨hp⟩
    have pn : IsPGroup p N := fun x => ⟨1,by simpa using exp x⟩
    obtain ⟨K,nk,c,⟨f⟩⟩ := e.quotient N
    have pk : IsPGroup p K := IsPGroup.iff_card.mpr (by rw [c]; exact IsPGroup.iff_card.mp pn)
    let : Group.IsSolvable K := @IsNilpotent.to_isSolvable _ _ pk.isNilpotent
    let : Group.IsSolvable (H ⧸ N) := @Group.isSolvable_of_surjective _ _ _ _ _ (QuotientGroup.mk'_surjective N) ‹Group.IsSolvable H›
    have lt : Nat.card (H ⧸ N) < Nat.card H := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr ne)
    have : Group.IsSolvable (G ⧸ K) := ih _ lt f rfl
    exact Group.isSolvable_of_subgroup_quotient K

theorem solvable_group_iff : Group.IsSolvable G ↔ Group.IsSolvable H :=
  ⟨fun _ => e.symm.solvable_group,fun _ => e.solvable_group⟩

end CatLib.FusionRulesEquiv
