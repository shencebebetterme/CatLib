/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:38:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OmissionNeighbor

/-! # Two simultaneous contributions from each adjacent pair -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r

private theorem double_count {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P Q : End ℂ V) (W U Z : Submodule ℂ V)
    (left : U ≤ (W ⊓ LinearMap.ker Q).map P)
    (right : Z ≤ (W ⊓ LinearMap.ker P).map Q) :
    finrank ℂ U + finrank ℂ Z + finrank ℂ ↥(W ⊓ LinearMap.ker P ⊓ LinearMap.ker Q) ≤
      finrank ℂ W := by
  let F := (P.prod Q).comp W.subtype
  have cover : U.prod Z ≤ LinearMap.range F := by
    rintro ⟨u,z⟩ h
    obtain ⟨a,⟨ha,qa⟩,rfl⟩ := left h.1
    obtain ⟨d,⟨hd,pd⟩,rfl⟩ := right h.2
    refine ⟨⟨a+d,W.add_mem ha hd⟩,?_⟩
    change (P (a+d),Q (a+d)) = _
    rw [map_add,map_add,show P d = 0 from pd,show Q a = 0 from qa,add_zero,zero_add]
  have eq : (LinearMap.ker F).map W.subtype = W ⊓ LinearMap.ker P ⊓ LinearMap.ker Q := by
    ext v
    constructor
    · rintro ⟨x,h,rfl⟩
      have e : (P x.val,Q x.val) = 0 := h
      exact ⟨⟨x.property,congrArg Prod.fst e⟩,congrArg Prod.snd e⟩
    intro h
    exact ⟨⟨v,h.1.1⟩,Prod.ext h.1.2 h.2,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq,← F.finrank_range_add_finrank_ker]
  let G := U.subtype.prodMap Z.subtype
  have into (a : ↥U × ↥Z) : G a ∈ LinearMap.range F := cover ⟨a.1.property,a.2.property⟩
  have inj : Function.Injective (G.codRestrict _ into) := by
    intro x y h
    have e : (x.1.val,x.2.val) = (y.1.val,y.2.val) := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod] at le
  exact Nat.add_le_add_right le _

def jointFixed (l i m j : S) :=
  fixed B i m ⊓ LinearMap.ker (changeMap B i j) ⊓ LinearMap.ker (changeMap B m l)

theorem refined_sum [FiniteDimensional ℂ B] (l i m j : S) :
    finrank ℂ (refined B i m j l) + finrank ℂ (refined B m i l j) +
      finrank ℂ (jointFixed B l i m j) ≤ finrank ℂ (fixed B i m) := by
  have sym : fixed B i m = fixed B m i := by
    ext v
    exact ⟨fun h a d am dm ai di => h a d ai di am dm,fun h a d ai di am dm => h a d am dm ai di⟩
  apply double_count (changeMap B i j) (changeMap B m l) (fixed B i m)
  · exact inf_le_right
  rw [sym]
  exact inf_le_right

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (size : 6 ≤ S.card)

include w size in
theorem pair_bound {l i m j : S} (h : Four l i m j) :
    finrank ℂ (fixed B i i) + finrank ℂ (fixed B m m) + 2 * finrank ℂ (invisible B) +
      finrank ℂ (jointFixed B l i m j) ≤ finrank ℂ (fixed B i m) := by
  have left := refined_bound w size h
  have right := refined_bound w size h.reverse
  have both := refined_sum B l i m j
  omega

end CatLib.Frobenius.External.Chord.Defect
