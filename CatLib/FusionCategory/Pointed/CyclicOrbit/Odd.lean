/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:13:09 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Realize
public import CatLib.GroupTheory.Dihedral.Divisors
public import CatLib.GroupTheory.Dihedral.UnitaryDivisors

/-! # The distinguished Lagrangians of an odd dihedral group -/

@[expose] public section
noncomputable section
namespace CatLib.Dihedral
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec DoubleTriple
open TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} [NeZero n]
local notation "D" => DihedralGroup n
local notation "h₀" => trivialTwist k (DihedralGroup n)
local notation "S₀" => canonicalCopy (𝕜 := k) (DihedralGroup n)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k (DihedralGroup n)))
local notation "O" => representationOrbit (𝕜 := k) (DihedralGroup n)

scoped instance (m : ℕ) : (rotor n m).Normal := normal_of_le (rotor_le _)

scoped instance (m : ℕ) : IsCyclic (rotor n m) := by unfold rotor; infer_instance

/-- The parameter here is the order of the rotation subgroup. -/
def point (m : Unitary n) : O := ⟨(diagonal kˣ (rotor n m.val)).subcategory (h₀),by
  obtain ⟨W,d,t⟩ := (complement_iff (rotor_le (n := n) m.val)).mpr
    (by rw [rotor_card m.property.1]; exact m.property.2)
  obtain ⟨a,e⟩ := realize k d t
  rw [← e]
  exact (S₀).property.smul a⟩

theorem point_injective : Function.Injective (point k (n := n)) := by
  intro m l e
  let f := lagrangianClassification (h₀) (trivial_normalized (𝕜 := k) (D))
  have he := congrArg Subtype.val e
  have eq := f.injective (show
    f ⟨_,diagonal_alternating kˣ (rotor n m.val)⟩ =
    f ⟨_,diagonal_alternating kˣ (rotor n l.val)⟩ from Subtype.ext he)
  have h : rotor n m.val = rotor n l.val := congrArg DoubleTriple.K (congrArg Subtype.val eq)
  exact Subtype.ext ((rotor_card m.property.1).symm.trans
    ((congrArg (fun U : Subgroup (D) => Nat.card U) h).trans (rotor_card l.property.1)))

variable (odd : Odd n) (ne : n ≠ 1)

include odd ne in
theorem point_surjective : Function.Surjective (point k (n := n)) := by
  intro S
  obtain ⟨a,e⟩ := RepCopy.transitive (S₀).property S.property
  obtain ⟨U,nu,cu,hu,f⟩ := diagonal_image (rotations n) (maximal odd ne) ⊥ a
  rw [← canonical_diagonal] at f
  have c := complementary_supports (rotations n) (maximal odd ne) a U f
  have d := divides hu
  have h : rotor n (Nat.card U) = U := le_antisymm
    ((le_iff (rotor_le _) hu).mpr (dvd_of_eq (rotor_card d)))
    ((le_iff hu (rotor_le _)).mpr (dvd_of_eq (rotor_card d).symm))
  refine ⟨⟨Nat.card U,d,(complement_iff hu).mp c⟩,Subtype.ext ?_⟩
  change (diagonal kˣ (rotor n (Nat.card U))).subcategory (h₀) = S.val
  refine Eq.trans ?_ (f.symm.trans e)
  congr 1
  exact DoubleTriple.ext h h rfl

/-- Nikshych–Riepel, Proposition 11.3. -/
def distinguished (odd : Odd n) (ne : n ≠ 1) : Unitary n ≃ O :=
  Equiv.ofBijective (point k) ⟨point_injective k,point_surjective k odd ne⟩

include odd ne in
theorem orbit_card : Nat.card (O) = 2 ^ n.primeFactors.card :=
  (Nat.card_congr (distinguished k odd ne).symm).trans Unitary.card

end CatLib.Dihedral