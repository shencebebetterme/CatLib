/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 20:13:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DetectedLifting
public import CatLib.FusionCategory.Frobenius.NormalizedBoundary

/-! # Fixed-vector lifting at the full set of cuts

All reorderings of proper split products lie in the kernel of the
permutation map. At the full set of cuts this is exactly the moving
subgroup. Joint detection on the cover thus applies to simple quotients
of any lifting problem on that subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open ArtinBraid Disk.Cuts Sphere ColoredBraid Boundary Constituent groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace Constituent
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V}

theorem FixedLift.pull_surjective (h : FixedLift ρ) (f : H →* G) (onto : Function.Surjective f) :
    FixedLift (ρ.comp f) :=
  h.transport (LinearEquiv.refl ℂ V) f onto (fun _ _ => rfl)

theorem FixedLift.comap (P Q : Subgroup G) (le : P ≤ Q)
    (h : FixedLift (ρ.comp P.subtype)) :
    FixedLift ((ρ.comp Q.subtype).comp (P.comap Q.subtype).subtype) := by
  let f : P.comap Q.subtype →* P :=
    (Q.subtype.comp (P.comap Q.subtype).subtype).codRestrict P fun x => x.property
  exact h.pull_surjective f fun x => ⟨⟨⟨x.val,le x.property⟩,x.property⟩,rfl⟩

end Constituent

namespace Disk.Cuts
variable {I : Type 1} {n : ℕ} (r : ℕ) (w : Fin n → I)

theorem moving_le_pure (a : GroupOn n) (S : Finset ℕ) :
    moving r w a S ≤ (perm r (stabilizer w)).ker := by
  rw [moving_le]
  intro i _ j _ _
  change endpointPerm n (a * (between n i j).val * a⁻¹) = 1
  rw [map_mul,map_mul,show endpointPerm n (between n i j).val = 1 from (between n i j).property,
    mul_one,map_inv,mul_inv_cancel]

theorem root_eq : moving r w 1 (Finset.Icc 1 n) = (perm r (stabilizer w)).ker :=
  le_antisymm (moving_le_pure r w _ _) (root r w)

theorem glue_le_root (a : GroupOn n) (S : Finset ℕ) (i k : ℕ) (ok : S ⊆ Finset.Icc 1 n) :
    (glue r w a S i k ok).range ≤ moving r w 1 (Finset.Icc 1 n) := by
  rintro _ ⟨⟨x,y⟩,rfl⟩
  rw [root_eq]
  exact Subgroup.mul_mem _ (moving_le_pure r w a _ x.property) (moving_le_pure r w a _ y.property)

variable {r w} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Colored r w) V)

theorem fixedLift_root (ref : External.NormalizedBoundary) (hr : 0 < r) (hn : 5 ≤ n)
    (small : ∀ a S, S ⊆ Finset.Icc 1 n → S.card < n →
      FixedLift (ρ.comp (moving r w a S).subtype)) :
    FixedLift (ρ.comp (moving r w 1 (Finset.Icc 1 n)).subtype) := by
  let P := moving r w 1 (Finset.Icc 1 n)
  let D : Set (Subgroup P) := {L | FixedLift ((ρ.comp P.subtype).comp L.subtype)}
  suffices Detects D from this.fixedLift fun _ h => h
  have card : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  obtain ⟨G,grp,q,J,H,inst,d,onto,inj,cover⟩ :=
    ref w r hr 1 (Finset.Icc 1 n) le_rfl (by omega)
  intro B fd ss b hb
  let : FiniteDimensional ℂ (pull B q) := inferInstanceAs (FiniteDimensional ℂ B)
  have sem : (pull B q).ρ.IsSemisimpleRepresentation := by
    apply factor_semisimple ss q
    intro x
    obtain ⟨g,rfl⟩ := onto x
    exact ⟨g,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
  have van : H1π (pull B q) (restrict b q) = 0 := by
    refine inj _ sem _ fun j => (trivialAlong_iff _ _).mp ?_
    obtain ⟨a,T,ok,i,k,size,⟨_,_,_,hi,hk⟩,im⟩ := cover j
    let L := (glue r w a T i k ok).range
    have hl : L.comap P.subtype ∈ D :=
      FixedLift.comap L P (glue_le_root r w a T i k ok)
        (FixedLift.commuting _ _ (separated r w a T ok i k)
          (small a _ ((inner_le T i k).trans ok) (by omega))
          (small a _ ((outer_le T i k).trans ok) (by omega)))
    obtain ⟨x,hx⟩ := hb _ hl
    exact ⟨x,fun y => hx ⟨q (d j y),im y⟩⟩
  obtain ⟨x,hx⟩ := (trivialAlong_iff b q).mpr van
  refine (H1π_eq_zero_iff b).mpr ⟨x,funext fun y => ?_⟩
  obtain ⟨z,rfl⟩ := onto y
  exact hx z

end Disk.Cuts
end CatLib.Frobenius
