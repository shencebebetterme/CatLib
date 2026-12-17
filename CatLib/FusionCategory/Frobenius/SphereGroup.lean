/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:50:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SphereTwist

/-! # The colored disk group with sphere and twist-power relations

We use the algebraic quotient throughout. Relating this presentation
to the geometry of ordered moduli is a separate problem. Individual
frames are suppressed since their action on the diagonal colors is
trivial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open ArtinBraid BraidPadding ColoredBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (r : ℕ) (L : Subgroup (GroupOn n))

def twists : Set L := {b | DiskTwist b.val}

def exponent (b : L) : ℕ := if OuterTwist b.val then 1 else r

abbrev relations := TwistQuotient.relations (twists L) (exponent r L)

abbrev Quot := L ⧸ relations r L

abbrev projection : L →* Quot r L := QuotientGroup.mk' _

theorem projection_surjective : Function.Surjective (projection r L) :=
  QuotientGroup.mk_surjective

theorem lift_condition {M : Type*} [Monoid M] (φ : L →* M)
    (h : ∀ b : L, DiskTwist b.val → φ (b^r) = 1)
    (o : ∀ b : L, OuterTwist b.val → φ b = 1) :
    relations r L ≤ φ.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨b,hb,rfl⟩
  change φ (b ^ exponent r L b) = 1
  unfold exponent
  split
  · rename_i e
    rw [pow_one,o b e]
  · exact h b hb

theorem kill_outer (b : L) (hb : OuterTwist b.val) : b ∈ relations r L := by
  apply Subgroup.subset_normalClosure
  exact ⟨b,hb.disk,show b^exponent r L b = b by rw [exponent,ite_eq_left hb,pow_one]⟩

def perm : Quot r L →* Equiv.Perm (Fin n) :=
  QuotientGroup.lift (relations r L) ((endpointPerm n).comp L.subtype)
    (lift_condition r L _ (fun b hb => by
      rw [map_pow]
      change endpointPerm n b.val ^ r = 1
      rw [hb.pure,one_pow]) (fun _ hb => hb.disk.pure))

@[simp] theorem perm_project (b : L) :
    perm r L (projection r L b) = endpointPerm n b.val := rfl

abbrev Ordered (r n : ℕ) := Quot r (endpointPerm n).ker

variable {I : Type*} (w : Fin n → I)

abbrev Colored := Quot r (stabilizer w)

abbrev includePure : (endpointPerm n).ker →* stabilizer w :=
  Subgroup.inclusion (pure_le_stabilizer w)

/-- The ordered quotient acts through the colored quotient. -/
def orderedMap : Ordered r n →* Colored r w := by
  let f := (projection r (stabilizer w)).comp (includePure w)
  refine QuotientGroup.lift _ f ?_
  apply lift_condition
  · intro b hb
    by_cases ho : OuterTwist b.val
    · have he : f b = 1 := (QuotientGroup.eq_one_iff _).mpr (kill_outer r _ _ ho)
      rw [map_pow,he,one_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply Subgroup.subset_normalClosure
    refine ⟨includePure w b,hb,?_⟩
    change (includePure w b) ^ exponent r _ _ = includePure w (b ^ r)
    rw [map_pow,exponent,ite_eq_right (show ¬ OuterTwist (includePure w b).val from ho)]
  · intro b hb
    exact (QuotientGroup.eq_one_iff _).mpr (kill_outer r _ _ hb)

theorem ordered_range : (orderedMap r w).range = (perm r (stabilizer w)).ker := by
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := projection_surjective r _ b
    exact a.property
  · intro b hb
    obtain ⟨a,rfl⟩ := projection_surjective r _ b
    exact ⟨projection r _ (⟨a.val,hb⟩ : (endpointPerm n).ker),rfl⟩

end CatLib.Frobenius.Sphere
