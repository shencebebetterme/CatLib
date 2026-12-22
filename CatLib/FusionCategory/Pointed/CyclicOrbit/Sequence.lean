/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:20:54 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Complement
public import CatLib.FusionCategory.Center.GrassmannianOrder
public import CatLib.GroupTheory.SquareAction

/-! # The exact sequence from a cyclic maximal abelian normal subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec DoubleTriple
open TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {G : Type} [Group G] [Fintype G]
local notation "S₀" => canonicalCopy (𝕜 := k) G
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "O" => representationOrbit (𝕜 := k) G
local notation "Stab" => MulAction.stabilizer (A) (Subtype.val (S₀))
local notation "ρ" => MulAction.toPermHom (A) (O)

def outerStabilizer (van : Subsingleton (ScalarH2 G kˣ)) : OuterAut G ≃* Stab := by
  let i : OuterAut G →* StabilizerParameters (𝕜 := k) G := SemidirectProduct.inr
  have sur : Function.Surjective i := by
    rintro ⟨c,o⟩
    rw [van.allEq c 1]
    exact ⟨o,rfl⟩
  exact (MulEquiv.ofBijective i ⟨SemidirectProduct.inr_injective,sur⟩).trans
    (stabilizerEquiv G)

variable (R : Subgroup G) [IsCyclic R]
  (maximal : ∀ U : Subgroup G, U.Normal → IsMulCommutative U → U ≤ R)

include maximal

theorem cyclic_kernel : (ρ).ker = (Stab) := by
  let x : O := ⟨(S₀).val,(S₀).property⟩
  have fix (a : A) : (a^2) • x = x := Subtype.ext (orbit_square R maximal a)
  rw [SquareAction.kernel fix]
  ext a
  rw [MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff]
  exact Subtype.ext_iff

theorem cyclic_image {d : ℕ} (card : Nat.card (O) = 2^d) :
    Nonempty ((ρ).range ≃* SquareAction.Bits d) := by
  let x : O := ⟨(S₀).val,(S₀).property⟩
  have fix (a : A) : (a^2) • x = x := Subtype.ext (orbit_square R maximal a)
  exact SquareAction.image fix card

theorem cyclic_sequence {d : ℕ} (card : Nat.card (O) = 2^d)
    {H : Type} [Group H] (s : H ≃* Stab) :
    ∃ i : H →* A, ∃ p : (A) →* SquareAction.Bits d,
      Function.Injective i ∧ i.range = p.ker ∧ Function.Surjective p ∧ p.ker = (Stab) := by
  obtain ⟨e⟩ := cyclic_image k R maximal card
  let i := (Stab).subtype.comp s.toMonoidHom
  let p := e.toMonoidHom.comp (ρ).rangeRestrict
  have ker : p.ker = Stab := by
    rw [← cyclic_kernel k R maximal]
    ext a
    change e ((ρ).rangeRestrict a) = 1 ↔ (ρ) a = 1
    rw [← map_one e,e.injective.eq_iff]
    exact Subtype.ext_iff
  refine ⟨i,p,Subtype.val_injective.comp s.injective,?_,
    e.surjective.comp (ρ).rangeRestrict_surjective,ker⟩
  rw [ker]
  exact le_antisymm (by rintro _ ⟨a,rfl⟩; exact (s a).property)
    (fun x hx => ⟨s.symm ⟨x,hx⟩,congrArg Subtype.val (s.apply_symm_apply _)⟩)

end CatLib.TwistedGradedVec