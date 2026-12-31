/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:07:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Intertwining

/-! # Restoring the word basis after a change of generators
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable {H : Type} [Group H] {L : MRep H D R} {B X Y : MRep G D R}
    {U : Matrix D D R}

def interpolate (a : D → H) (L : MRep H D R) : (D → R) →ₗ[R] Matrix D D R :=
  Fintype.linearCombination R (L ∘ a)

theorem Based.interpolate_col {a : D → H} (v : Based a o L) (g : H) :
    interpolate a L ((L g).col o) = L g := by
  rw [interpolate,Fintype.linearCombination_apply]
  exact (v.expansion g).symm

theorem normalized_expansion {a : D → H} (v : Based a o L) (s : G →* H)
    (e : b o = 1) (i : Intertwines (L.comp s) Y (columns b o (L.comp s))) (g : G) :
    L (s g) = ∑ j, Y g j o • L (s (b j)) := by
  have q : (L (s g)).col o = ∑ j, Y g j o • (L (s (b j))).col o := by
    rw [← show (columns b o (L.comp s)).mulVec ((Y g).col o) = (L (s g)).col o from
      i.columns e g]
    funext k
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have h := congrArg (interpolate a L) q
  simp only [v.interpolate_col,map_sum,map_smul] at h
  exact h

theorem normalized_based {a : D → H} (v : Based a o L) (s : G →* H)
    (e : b o = 1) (i : Intertwines (L.comp s) Y (columns b o (L.comp s))) :
    Based b o Y := by
  refine ⟨e,i.action e,fun g => ?_⟩
  apply i.unit.mul_right_inj.mp
  rw [i.commutes,MonoidHom.comp_apply,normalized_expansion v s e i g,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm,i.commutes,smul_mul_assoc]; rfl

open IsLocalRing
variable [IsLocalRing R]

theorem normalize (v : Based b o B) {a : D → H} (w : Based a o L) (s : G →* H)
    (r : scalar (residue R) B = scalar (residue R) (L.comp s)) :
    ∃ (Y : MRep G D R) (U : Matrix D D R), Intertwines (L.comp s) Y U ∧ Based b o Y ∧
      scalar (residue R) B = scalar (residue R) Y ∧ (residue R).mapMatrix U = 1 := by
  have u : (residue R).mapMatrix (columns b o (L.comp s)) = 1 := by
    rw [map_columns,← r,(v.scalar _).columns_one]
  obtain ⟨Y,i⟩ := exists_intertwiner (L.comp s) (unit_of_residue (u.symm ▸ isUnit_one))
  exact ⟨Y,_,i,normalized_based w s v.unit i,r.trans (i.reduce _ u),u⟩

end CatLib.Frobenius.Deformation
