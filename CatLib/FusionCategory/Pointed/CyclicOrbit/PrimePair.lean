/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:49:40 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Reflection
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Realize
public import CatLib.GroupTheory.PrimeProduct.Outer

/-! # The two Lagrangians for nonabelian groups of order pq -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct.Frame
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G
open FusionCenter DoubleTriple Limits BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (D : Frame p q G)
variable [Fintype G] [IsAlgClosed k] [CharZero k]
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))
local notation "N" => trivial_normalized (𝕜 := k) G
local notation "Stab" => MulAction.stabilizer (A) (S₀)
local notation "L" => DoubleTriple.subcategory (trivialTwist k G) (diagonal kˣ D.R)

open TwistedGradedVec.TwoFactors

def action : Affine G (ZMod q) where
  shift := D.shift
  scale := (Units.coeHom _).comp D.scale
  law x y := (D.parts x y).1

def inverseProjection : G →* D.K := (MulEquiv.inv D.K).toMonoidHom.comp D.projection

omit [Fintype G] in
theorem dual (x y : G) (h : D.projection x = D.inverseProjection y) :
    D.action.scale x * D.action.scale y = 1 := by
  change D.projection x = (D.projection y)⁻¹ at h
  change (D.scale x).val * (D.scale y).val = 1
  rw [← D.scale_proj x,← D.scale_proj y,h,Subgroup.coe_inv,map_inv,Units.inv_mul]

variable (k) in
theorem realize : ∃ a : A, a • S₀ = L := by
  obtain ⟨χ,inj⟩ := Affine.character k q
  let l := D.projection
  let r := D.inverseProjection
  let P : SubgroupDatum (trivialTwist k (G × Gᵐᵒᵖ)) :=
    ⟨graph l r,Affine.cocycle l r D.action D.action χ,
      Affine.law_cocycle l r D.action D.action χ D.dual⟩
  refine TwistedGradedVec.TwoFactors.realize k P ?adm D.R ?_
  · apply Affine.admissible l r D.action D.action χ D.onto D.dual inj
    intro y hy h
    change (D.projection y)⁻¹ = 1 at hy
    have t := inv_eq_one.mp hy
    have e : D.shift (D.r 1) * D.shift y = 0 := h (D.r 1) (D.projection_r 1)
    rw [D.shift_r,one_mul] at e
    exact (D.write y).symm.trans (by rw [e,D.zero,show D.tail y = 1 from t,one_mul]; rfl)
  intro x
  rw [show P.H = graph l r from rfl,left_graph]
  exact D.projection_iff x

omit hp [Fintype G] in
theorem nonzero : D.r 1 ≠ 1 := by
  rw [← D.zero,D.inj.ne_iff]
  exact one_ne_zero

include D in
theorem points (S : Sub) (s : S ∈ grassmannian (𝕜 := k) G) : S = S₀ ∨ S = L := by
  obtain ⟨⟨P,hP⟩,e⟩ := (lagrangianClassification (h₀) (N)).surjective ⟨S,s⟩
  have le := D.maximal P.K P.normalK hP.abelian
  let := P.normalK
  have cyc : IsCyclic P.K := isCyclic_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)
  have eq : S = (diagonal kˣ P.K).subcategory (h₀) := (congrArg Subtype.val e).symm.trans
    (congrArg (fun T : DoubleTriple (fun _ _ _ : G => (1 : kˣ)) => T.subcategory (h₀)) hP.eq_diagonal)
  have d := Subgroup.card_dvd_of_le le
  rw [D.cr] at d
  rcases (Nat.dvd_prime hq.out).mp d with h|h
  · left
    rw [eq,canonical_diagonal]
    congr 1
    have w := P.K.eq_bot_of_card_eq h
    exact DoubleTriple.ext w w rfl
  right
  rw [eq]
  congr 1
  have w := Subgroup.eq_of_le_of_card_ge le (by rw [D.cr,h])
  exact DoubleTriple.ext w w rfl

include D in
variable (k) in
theorem index_two :
    (Stab).index = 2 := by
  rw [(canonicalCopy (𝕜 := k) G).property.stabilizer_index,
    Nat.card_eq_two_iff' (canonicalCopy (𝕜 := k) G)]
  obtain ⟨a,e⟩ := D.realize k
  refine ⟨⟨_,(canonicalCopy (𝕜 := k) G).property.smul a⟩,?_,?_⟩
  · intro h
    exact moves_point D.R _ D.nonzero (D.mem 1) (e.symm.trans (congrArg Subtype.val h))
  rintro ⟨S,h⟩ ne
  exact Subtype.ext (((D.points S h.lagrangian).resolve_left
    (fun u => ne (Subtype.ext u))).trans e.symm)

end CatLib.PrimeProduct.Frame