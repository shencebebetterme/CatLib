/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:10:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedChart
public import CatLib.FusionCategory.Frobenius.NormalizedBoundary

/-! # Passing from the standard ordered boundary to all colored cuts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid BraidPadding Sphere ColoredBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a b : GroupOn n)

def orderedMoving (S : Finset ℕ) : Subgroup (Ordered r n) :=
  Subgroup.closure {g | ∃ i ∈ S, ∃ j ∈ S, i < j ∧
    reorder r b (projection r _ (between n i j)) = g}

theorem chartMap_reorder (i j : ℕ) :
    chartMap r w a (reorder r b (projection r _ (between n i j))) = loop r w (a*b) i j := by
  apply congrArg (projection r (stabilizer w))
  apply Subtype.ext
  change a * (b * (between n i j).val * b⁻¹) * a⁻¹ =
    a*b * (between n i j).val * (a*b)⁻¹
  group

theorem orderedMoving_map (S : Finset ℕ) :
    (orderedMoving r b S).map (chartMap r w a) = moving r w (a*b) S := by
  rw [orderedMoving,MonoidHom.map_closure,moving]
  apply congrArg Subgroup.closure
  ext g
  constructor
  · rintro ⟨_,⟨i,hi,j,hj,h,rfl⟩,rfl⟩
    exact ⟨i,hi,j,hj,h,(chartMap_reorder r w a b i j).symm⟩
  · rintro ⟨i,hi,j,hj,h,rfl⟩
    exact ⟨_,⟨i,hi,j,hj,h,rfl⟩,chartMap_reorder r w a b i j⟩

theorem ordered_split_map {S : Finset ℕ} (ok : S ⊆ Finset.Icc 1 n) (i j : ℕ) :
    (orderedMoving r b (inner S i j) ⊔ orderedMoving r b (outer S i j)).map (chartMap r w a)
      ≤ (glue r w (a*b) S i j ok).range := by
  rw [Subgroup.map_sup,orderedMoving_map,orderedMoving_map]
  apply sup_le
  · intro g hg
    exact ⟨(⟨g,hg⟩,1),mul_one g⟩
  · intro g hg
    exact ⟨(1,⟨g,hg⟩),one_mul g⟩

end CatLib.Frobenius.Disk.Cuts

namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk.Cuts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- [16, Cor. 5.5(3)] in the ordered coordinates of [15, §2].
The central packets are in standard position. Each component of the
normalized boundary splits them into two branches after reordering. -/
def OrderedBoundaryAt (n r : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → 5 ≤ S.card →
    ∃ (G : Type) (_ : Group G) (q : G →* Ordered r n)
      (J : Type) (H : J → Type) (_ : ∀ j, Group (H j)) (d : ∀ j, H j →* G),
    q.range = orderedMoving r 1 S ∧ JointRestriction d ∧
    ∀ j, ∃ (b : GroupOn n) (T : Finset ℕ) (i k : ℕ), T ⊆ Finset.Icc 1 n ∧
      T.card = S.card ∧ Proper T i k ∧
      (q.comp (d j)).range ≤ orderedMoving r b (inner T i k) ⊔ orderedMoving r b (outer T i k)

def OrderedBoundary : Prop := ∀ (n r : ℕ), 0 < r → OrderedBoundaryAt n r

theorem OrderedBoundary.colored (ref : OrderedBoundary) : NormalizedBoundary := by
  intro I n w r hr a S ok size
  obtain ⟨G,grp,q,J,H,inst,d,im,inj,cover⟩ := ref n r hr S ok size
  let f := chartMap r w a
  have eq : q.range.map f = moving r w a S := by
    rw [im,orderedMoving_map,mul_one]
  have mem (g : G) : f (q g) ∈ moving r w a S := eq.le ⟨_,⟨g,rfl⟩,rfl⟩
  refine ⟨G,grp,(f.comp q).codRestrict _ mem,J,H,inst,d,?_,inj,?_⟩
  · intro x
    obtain ⟨_,⟨y,rfl⟩,he⟩ := eq.ge x.property
    exact ⟨y,Subtype.ext he⟩
  · intro j
    obtain ⟨b,T,i,k,ok',card,proper,le⟩ := cover j
    exact ⟨a*b,T,ok',i,k,card,proper,fun x =>
      ordered_split_map r w a b ok' i k ⟨_,le ⟨x,rfl⟩,rfl⟩⟩

end CatLib.Frobenius.External
