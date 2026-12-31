/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:17:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SheetFiniteness

/-! # Adic descent to prime-to-p quotients
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing External.Companion External.Companion.Weights Filter Topology
open Pencil
variable {I D R S F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [Group G] [TopologicalSpace G] {x : F} {J : Chart x G}
    {L : MRep G D R} {U : Matrix D D R} {α : F →* F} {σ : G →* G} {p ℓ : ℕ}
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [T2Space G] {s : F →* G}
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {B : MRep F D R}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [IsTopologicalGroup F] in
theorem Adic.closed (t : Adic B) : IsClosed (B.ker : Set F) := by
  apply isClosed_iff_frequently.mpr
  intro x h
  apply MonoidHom.mem_ker.mpr
  apply all_matrices
  intro n
  obtain ⟨g,m,v⟩ := (h.and_eventually (t n x)).exists
  exact v.symm.trans (congrArg (level R n).mapMatrix (show B g = 1 from m))

omit [T2Space F] [TotallyDisconnectedSpace F] [IsTopologicalGroup F]
    [IsAdicComplete (maximalIdeal R) R] in
theorem Adic.factor (t : Adic B) (c : Continuous s) (a : Surjective s) (k : s.ker ≤ B.ker) :
    ∃ L : MRep G D R, Adic L ∧ ∀ g, L (s g) = B g := by
  obtain ⟨j,h⟩ := a.hasRightInverse
  have e (x : F) : B (j (s x)) = B x := by
    have m : B (j (s x) * x⁻¹) = 1 := k (show j (s x) * x⁻¹ ∈ s.ker by
      rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel])
    rw [← one_mul (B x),← m,← map_mul,inv_mul_cancel_right]
  let Y : MRep G D R :=
    { toFun := B ∘ j
      map_one' := by simpa only [map_one,comp_apply] using e 1
      map_mul' g l := by
        obtain ⟨x,rfl⟩ := a g
        obtain ⟨y,rfl⟩ := a l
        simp only [comp_apply]
        rw [← map_mul s,e,e,e,map_mul] }
  refine ⟨Y,fun n => ?_,e⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mp
  intro S
  apply (c.isClosedMap.isQuotientMap c a).isCoinducing.isOpen_preimage.mp
  have w : (Deformation.scalar (level R n) Y) ∘ s = Deformation.scalar (level R n) B :=
    funext fun g => congrArg (level R n).mapMatrix (e g)
  rw [← preimage_comp,w]
  exact (IsLocallyConstant.iff_eventually_eq _).mpr (t n) S

theorem Adic.descend (h : Comparison p s) (t : Adic B) (v : ∀ g, Primary p g → B g = 1) :
    ∃ L : MRep G D R, Adic L ∧ ∀ g, L (s g) = B g :=
  t.factor h.cont h.onto (h.finite.ker_le h.prime B.ker t.closed v)

theorem fixed_of_comparison [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (h : Comparison p s) (e : ∀ g, s (α g) = σ (s g))
    (a : FixedFinite ℓ p σ) : FixedFinite ℓ p α := by
  intro R _ _ _ _ _ _ _ c D _ _ B t z U u
  obtain ⟨M,l,k⟩ := t.descend h z
  have v (g : G) (y : Primary p g) : M g = 1 := by
    obtain ⟨b,rfl⟩ := h.onto g
    obtain ⟨x,w,r⟩ := y.lift h.prime h.cont
    rw [← r,k,z x w]
  have i : Intertwines (M.comp σ) M U := by
    refine ⟨u.unit,fun g => ?_⟩
    obtain ⟨x,rfl⟩ := h.onto g
    rw [MonoidHom.comp_apply,← e,k,k]
    exact u.commutes x
  exact (a R c D M l v U i).subset (range_subset_iff.mpr fun g => ⟨s g,k g⟩)

end CatLib.Frobenius.Deformation
