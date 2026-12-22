/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:44:46 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.SquareStabilizer
public import CatLib.FusionCategory.Pointed.Classical.Stabilizer
public import CatLib.GroupTheory.Octahedral.Symmetric

/-! # The Brauer–Picard group of vector spaces graded by the symmetries of the square -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open DihedralGroup CategoryTheory FusionCenter TwistedGradedVec TwistedGradedVec.SubgroupDatum
open TwistedGradedVec.Grassmannian DoubleTriple ScalarCocycle
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
local notation "D" => DihedralGroup 4
local notation "τ" => translation (1 : ZMod 4)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k (DihedralGroup 4)))
local notation "S₀" => canonicalCopy (𝕜 := k) (DihedralGroup 4)
local notation "h₀" => trivialTwist k (DihedralGroup 4)
local notation "O" => representationOrbit (𝕜 := k) (DihedralGroup 4)
local notation "S" => MulAction.stabilizer (A) (Subtype.val (S₀))
local notation "R" => rotations 4

/-- The four Klein points form a regular orbit of the canonical stabilizer.
The two fixed points correspond to the trivial and rotation subgroups. -/
theorem square_frame :
    ∃ y u : O, label y = diagonal kˣ (R) ∧ label u = diagonal kˣ evenKlein ∧
      Octahedral.Frame (A) (show O from S₀) y u := by
  obtain ⟨y,hy⟩ := exists_rotation k
  obtain ⟨u,hu⟩ := exists_even k
  let x : O := S₀
  have lx : (label x).K = ⊥ := (bot x).mpr rfl
  have ly : (label y).K = R := congrArg DoubleTriple.K hy
  have lu : (label u).K = evenKlein := congrArg DoubleTriple.K hu
  have d := detects_pair k (n := 2) 0
  have ny : R ≠ ⊥ := by
    intro e
    have t := mem_rotations (1 : ZMod 4)
    rw [e,Subgroup.mem_bot] at t
    exact absurd t (by decide)
  have a : sr 0 ∈ evenKlein := by rw [even_mem]; decide
  refine ⟨y,u,hy,hu,?_,stab_exponent d card_outer_four,?_,?_,?_,?_,?_,?_⟩
  · rw [stab_card d,card_outer_four]
  · intro e
    exact ny (ly.symm.trans (e ▸ lx))
  · intro e
    have t : evenKlein = ⊥ := lu.symm.trans (e ▸ lx)
    rw [t,Subgroup.mem_bot] at a
    exact absurd a (by decide)
  · intro e
    have t : evenKlein = R := lu.symm.trans (e ▸ ly)
    rw [t,rotation_iff] at a
    obtain ⟨i,b⟩ := a
    contradiction
  · exact fun g f => rotation_fixed ly g (congrArg Subtype.val f)
  · exact fun g f => square_free hu g (congrArg Subtype.val f)
  · intro v vx vy
    obtain ⟨g,m,t⟩ := square_move lu (t := v)
      (fun e => vx (Subtype.ext ((bot v).mp e))) (fun e => vy (rotation_unique e ly))
    exact ⟨g,Subtype.ext m,t⟩

/-- Lemma 9.1, equation (38). -/
theorem six_points : Nat.card (O) = 6 := by
  obtain ⟨_,_,_,_,h⟩ := square_frame k
  exact h.six

/-- Equation (40). The four letters are the Sylow 3-subgroups. -/
theorem square_symmetric : Nonempty ((A) ≃* Equiv.Perm (Fin 4)) := by
  obtain ⟨_,_,_,_,h⟩ := square_frame k
  exact h.symmetric

end CatLib.Dihedral