/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:03:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRows

/-! # Bounding individual ranks by the dimension lost on gluing -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000


variable {S : Finset ℕ} {p q : S}
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W)
    [FiniteDimensional ℂ W]
local notation "I" => active p q
local notation "C" => testValues M (active p q)
local notation "Z" => deletedValues p q M

def loss (p q : S) :=
  finrank ℂ (deletedValues p q M) - finrank ℂ (testValues M (active p q))

theorem loss_eq :
    loss M p q + finrank ℂ C = finrank ℂ Z :=
  Nat.sub_add_cancel (Submodule.finrank_mono global_le_local)

omit [FiniteDimensional ℂ W] in
theorem values_in_range (size : 3 ≤ (active p q).card) (i : S) (hi : i ∈ I) :
    Z ≤ LinearMap.range (M i - 1) := by
  obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne (show 1 < (active p q).card by omega) i
  intro u hu
  have h := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu j) hj
  obtain ⟨v,hv⟩ := h
  exact ⟨v,hv i (Finset.mem_erase.mpr ⟨ne.symm,hi⟩)⟩

theorem rank_upper (size : 3 ≤ (active p q).card) (i : S) (hi : i ∈ I) :
    ((active p q).card - 2) * loss M p q + finrank ℂ (LinearMap.range (M i - 1)) ≤
      finrank ℂ W := by
  let J := (active p q).erase i
  let R := rows M p q J
  let P := LinearMap.snd ℂ W W
  have fst : finrank ℂ ↥(R ⊓ LinearMap.ker P) ≤ finrank ℂ (LinearMap.ker (M i - 1)) := by
    let A := R ⊓ LinearMap.ker P
    let F := (LinearMap.fst ℂ W W).comp A.subtype
    have mem (a : A) : F a ∈ LinearMap.ker (M i - 1) := by
      have t := a.property.1.2 i hi (by simp [J])
      exact t.trans (show a.val.2 = 0 from a.property.2)
    have inj : Function.Injective (F.codRestrict _ mem) := by
      intro a b e
      exact Subtype.ext (Prod.ext (congrArg Subtype.val e)
        ((show a.val.2 = 0 from a.property.2).trans (show b.val.2 = 0 from b.property.2).symm))
    exact LinearMap.finrank_le_finrank_of_injective inj
  have snd : R.map P ≤ Z := by rintro _ ⟨z,h,rfl⟩; exact h.1
  have upper : finrank ℂ R ≤ finrank ℂ Z + finrank ℂ (LinearMap.ker (M i - 1)) := by
    rw [row_count]
    exact Nat.add_le_add (Submodule.finrank_mono snd) fst
  have lower := count_deletions M J (Finset.erase_subset _ _) _ (loss_eq M (p := p) (q := q)).le
  have base : finrank ℂ C ≤ finrank ℂ (rows M p q ∅) := by
    rw [row_count,image_empty]
    omega
  have card : J.card = (active p q).card - 2 + 1 := by
    unfold J
    rw [Finset.card_erase_of_mem hi]
    omega
  rw [card,Nat.succ_mul] at lower
  have eq := loss_eq M (p := p) (q := q)
  have := (M i - 1).finrank_range_add_finrank_ker
  change finrank ℂ (rows M p q ∅) + _ ≤ finrank ℂ R at lower
  omega

end CatLib.Frobenius.External.Chord.PacketTest
