/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:41:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimaryAvoidance
public import CatLib.FusionCategory.Frobenius.SplittingByPencils

/-! # Uniform control of the prime on a finite cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open External.Companion Growth Growth.Regular
open Topology Filter Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

namespace Chart
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {x : F} (D : Chart x G)

def GoodPrime (p : ℕ) : Prop := p.Prime ∧ Nat.card (Equiv.Perm D.Sheets) < p

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem stationary (q : D.GoodPrime p) {g : F} (h : Primary p g) (i : D.Sheets) :
    g⁻¹ • i = i := by
  let s := MulAction.toPermHom F D.Sheets
  have e : (s.ker : Set F) = ⋂ i : D.Sheets, {a : F | a⁻¹ • i = i} := by
    ext a
    rw [SetLike.mem_coe,MonoidHom.mem_ker,← inv_eq_one,← map_inv,mem_iInter]
    exact ⟨fun t i => DFunLike.congr_fun t i,fun t => Equiv.ext t⟩
  have o : IsOpen (s.ker : Set F) := by
    have : DiscreteTopology D.Sheets := QuotientGroup.discreteTopology D.op
    rw [e]
    exact isOpen_iInter_of_finite fun j => (isOpen_discrete {j}).preimage (D.action_continuous j)
  have v := h.trivial q.1 s o (Nat.not_dvd_of_pos_of_lt Nat.card_pos q.2)
  exact DFunLike.congr_fun (show s g⁻¹ = 1 by rw [map_inv,v,inv_one]) i

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem step_primary (q : D.GoodPrime p) {g : F} (h : Primary p g) (i : D.Sheets) :
    Primary p (D.step g i) := by
  apply Primary.map _ D.map.toMonoidHom D.map.continuous
  apply Primary.subgroup
  change Primary p ((D.rep i)⁻¹ * g * D.rep (g⁻¹ • i))
  rw [D.stationary q h]
  simpa only [inv_inv] using h.conjugate (D.rep i)⁻¹

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem suitable_of_primary [FiniteDimensional ℂ V] (q : D.GoodPrime p)
    (c : PlaceContinuous κ.toRingHom ρ) (h : ∀ g, Primary p g → ρ g = 1) :
    Suitable κ p D ρ := by
  apply avoids_of_primary q.1 (D.continuous (left_continuous c))
  intro g hg
  apply LinearMap.ext
  intro v
  funext i
  apply Subtype.ext
  rw [D.at_sheet,D.stationary q hg,left_apply,h _ (D.step_primary q hg i),one_mul]
  rfl

end Chart

end CatLib.Frobenius.Pencil
