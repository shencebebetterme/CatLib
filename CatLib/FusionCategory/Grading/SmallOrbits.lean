/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:46:13 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CoprimeTranslation
public import CatLib.FusionCategory.Grading.NilpotentMass
public import CatLib.FusionCategory.Grading.TambaraYamagamiDimension

/-!
# Invertible orbits when the group has prime order

A subgroup of prime order acting by left tensor product has only singleton
or free orbits. In particular all noninvertibles are fixed if their number
is smaller than the prime.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "P" => invertibles k C
local notation "B" => fusionBasedRingData (C := C) k
local notation "U" => fusionUnitClass (C := C) k

/-- A proper subcategory of a pointed prime-order category is trivial. -/
theorem trivial_or_top_of_prime {p : ℕ} (prime : p.Prime) {S T : ClosedSimpleClasses k C}
    (pt : T ≤ P) (size : T.fpDim = p) (le : S ≤ T) :
    S = trivial k ∨ S = T := by
  let s := Finset.univ.filter S.mem
  have dim : S.fpDim = s.card :=
    fpDim_eq_card_of_invertible k S fun _ h => pt (le h)
  have pos : s.card ≠ 0 := by
    intro z
    exact S.fpDim_pos.ne' (by rw [dim,z,Nat.cast_zero])
  have dvd : s.card ∣ p := dvd_of_integral_natCast_div (K := ℝ) pos (by
    rw [← size,← dim]
    exact relativeIndex_integral le)
  rcases (Nat.dvd_prime prime).mp dvd with h | h
  · left
    exact (trivial_le S).eq_or_lt.resolve_right (fun lt =>
      (strictMono_fpDim lt).ne (by rw [dim,h,Nat.cast_one,fpDim_trivial])) |>.symm
  · exact .inr (le.eq_or_lt.resolve_right fun lt => (strictMono_fpDim lt).ne (by rw [dim,h,size]))

omit [CharZero k] in
/-- The translation of a noninvertible simple is again noninvertible. -/
theorem translate_nonunit {g i : I} (hg : (P).mem g) (hi : ¬ (P).mem i) :
    ¬ (P).mem (translate k g i) := by
  intro t
  exact hi ((P).mul _ _ _ ((P).dual _ hg) t ((fusion_occurs_iff k _ _ _).mp
    (((B).occurs_left_dual ..).mp (translate_occurs k g i))))

omit [CharZero k] in
/-- Trivial stabilizer makes translation by invertibles injective. -/
theorem translate_injective_of_stabilizer (i : I) (h : leftStabilizer k i.rep = trivial k) :
    Function.Injective (fun g : (P).Label => translate k g.val i) := by
  intro a b eq
  have av := translate_occurs k a.val i
  change translate k a.val i = translate k b.val i at eq
  rw [eq] at av
  obtain ⟨m,u,v⟩ := ((B).occurs_assoc ((B).dual b.val) a.val i i).mpr
    ⟨_,av,((B).occurs_left_dual ..).mp (translate_occurs k b.val i)⟩
  have inv : IsTensorInvertible m.rep :=
    (P).mul _ _ _ ((P).dual _ b.property) a.property ((fusion_occurs_iff k _ _ _).mp u)
  have st : (leftStabilizer k i.rep).mem m :=
    ⟨inv,(invertible_occurs_dual_iff k inv i).mp (((B).occurs_right_dual ..).mp v)⟩
  rw [h] at st
  have unit : m = U := st
  rw [unit] at u
  exact Subtype.ext (((B).occurs_unit_right (fusionClassBasis_unit k) _ _).mp
    (((B).occurs_left_dual ..).mpr u)).symm

/-- If the invertibles have prime order and outnumber the noninvertibles,
each noninvertible is fixed by the full group of invertibles. -/
theorem fixes_of_small_complement {p : ℕ} (prime : p.Prime) (size : (P).fpDim = p)
    (small : Fintype.card I < p + p) (i : I) (hi : ¬ IsTensorInvertible i.rep) :
    (P) ≤ leftStabilizer k i.rep := by
  have le : leftStabilizer k i.rep ≤ (P) := fun _ h => h.1
  rcases trivial_or_top_of_prime prime le_rfl size le with trivial | same
  · have card : Fintype.card {i : I // (P).mem i} = p := by
      rw [Fintype.card_subtype]
      exact_mod_cast (fpDim_eq_card_of_invertible k (P) (fun _ x => x)).symm.trans size
    let f (g : (P).Label) : {j : I // ¬ (P).mem j} :=
      ⟨translate k g.val i,translate_nonunit g.property hi⟩
    have inj : Function.Injective f := fun _ _ e =>
      translate_injective_of_stabilizer i trivial (congrArg Subtype.val e)
    have bound := Fintype.card_le_of_injective f inj
    change Fintype.card {i : I // (P).mem i} ≤ _ at bound
    rw [Fintype.card_subtype_compl,card] at bound
    omega
  · exact same.ge

end CatLib.ClosedSimpleClasses
