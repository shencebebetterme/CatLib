/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:09:44 +08:00
-/
module

public import CatLib.GroupTheory.HomLift
public import Mathlib.GroupTheory.SchurZassenhaus

/-! # Coprime lifting through a group homomorphism

Schur–Zassenhaus applies to the pullback, so coprimality is needed only
for the acting group and the kernel. The kernel need not be abelian.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomLift

variable {E H G : Type*} [Group E] [Group H] [Group G]

theorem splitting_of_coprime (S : GroupExtension E H G)
    (cop : Nat.Coprime (Nat.card E) (Nat.card G)) : Nonempty S.Splitting := by
  have e : E ≃ S.inl.range := Equiv.ofBijective _ ⟨fun _ _ h =>
    S.inl_injective (congrArg Subtype.val h), S.inl.rangeRestrict_surjective⟩
  have c : Nat.Coprime (Nat.card S.rightHom.ker) S.rightHom.ker.index := by
    rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr S.rightHom_surjective, Subgroup.card_top,
      ← S.range_inl_eq_ker_rightHom,← Nat.card_congr e]
    exact cop
  obtain ⟨K,hK⟩ := Subgroup.exists_left_complement'_of_coprime c
  let f : K ≃* G := hK.QuotientMulEquiv.symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective S.rightHom S.rightHom_surjective)
  exact ⟨⟨K.subtype.comp f.symm.toMonoidHom,fun g => f.apply_symm_apply g⟩⟩

theorem nonempty_of_coprime {p : E →* H} {ρ : G →* H} (h : ∀ g, ρ g ∈ p.range)
    (cop : Nat.Coprime (Nat.card p.ker) (Nat.card G)) : Nonempty (Lift p ρ) :=
  (splittingEquiv h).nonempty_congr.mp (splitting_of_coprime _ cop)

end CatLib.HomLift
