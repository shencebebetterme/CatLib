/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Covering.GaugeHolonomy
public import CatLib.GroupTheory.OrbitMass

@[expose] public section

/-! # Conjugacy classes of holonomy representations -/

open CategoryTheory

namespace CatLib.HomotopyFinite

variable {M G : Type*} [TopologicalSpace M] [Group G] [PathConnectedSpace M]

/-- On a path-connected space as many gauge transformations fix a path transport as elements
commute with its holonomy. -/
theorem card_gauge_stabilizer (τ : PathTransport M G) (m : M) :
    Nat.card {k : M → G // τ.gauge k = τ} =
      Nat.card (Subgroup.centralizer (Set.range (τ.holonomyHom m))) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup M m) G
  let e : {k : M → G // τ.gauge k = τ} → MulAction.stabilizer G (τ.holonomyHom m) :=
    fun k => ⟨(k.val m)⁻¹, MulAction.mem_stabilizer_iff.mpr (MonoidHom.ext fun c => by
      rw [MonoidHom.conjMulAction_smul_apply, inv_inv, ← PathTransport.holonomyHom_gauge,
        k.property])⟩
  have hu (g : MulAction.stabilizer G (τ.holonomyHom m)) :
      ∃! k : M → G, τ = τ.gauge k ∧ k m = g.val⁻¹ := by
    apply τ.existsUnique_gauge
    intro c
    rw [inv_inv, ← MonoidHom.conjMulAction_smul_apply]
    exact (DFunLike.congr_fun (MulAction.mem_stabilizer_iff.mp g.property) c).symm
  rw [← MonoidHom.stabilizer_conjMulAction]
  refine Nat.card_eq_of_bijective e ⟨fun k l h => Subtype.ext ?_, fun g => ?_⟩
  · exact (hu (e k)).unique ⟨k.property.symm, (inv_inv _).symm⟩
      ⟨l.property.symm, by rw [h]; exact (inv_inv _).symm⟩
  · obtain ⟨k, ⟨hk, hkm⟩, -⟩ := hu g
    exact ⟨⟨k, hk.symm⟩, Subtype.ext ((congrArg Inv.inv hkm).trans (inv_inv _))⟩

/-- **Gauge classes are conjugacy classes.**  On a path-connected space, sending a path transport
to the class of its holonomy is a bijection from the gauge classes to the orbits of conjugation
on the homomorphisms of the fundamental group. -/
theorem exists_gaugeClass_equiv_conjClass (m : M) :
    ∃ Φ : Quotient (isIsomorphicSetoid (PathTransport M G)) ≃ @MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) _
        (MonoidHom.conjMulAction (FundamentalGroup M m) G),
      ∀ τ : PathTransport M G, Φ (Quotient.mk _ τ) =
        (Quotient.mk'' (τ.holonomyHom m) : @MulAction.orbitRel.Quotient G
          (FundamentalGroup M m →* G) _ (MonoidHom.conjMulAction (FundamentalGroup M m) G)) := by
  let _ := MonoidHom.conjMulAction (FundamentalGroup M m) G
  let F : Quotient (isIsomorphicSetoid (PathTransport M G)) →
      MulAction.orbitRel.Quotient G (FundamentalGroup M m →* G) :=
    Quotient.lift (fun τ => Quotient.mk'' (τ.holonomyHom m)) fun τ τ' h => by
      obtain ⟨k, hk⟩ := (PathTransport.isIsomorphic_iff_gauge _ _).mp h
      refine Quotient.sound' ((MonoidHom.mem_orbit_conjMulAction_iff _ _).2 ⟨k m, fun c => ?_⟩)
      rw [hk, PathTransport.holonomyHom_gauge]
      group
  refine ⟨Equiv.ofBijective F ⟨fun c c' => ?_, fun c => ?_⟩, fun τ => rfl⟩
  · induction c, c' using Quotient.inductionOn₂ with
    | _ τ τ' =>
      intro h
      obtain ⟨g, hg⟩ := (MonoidHom.mem_orbit_conjMulAction_iff _ _).1 (Quotient.exact' h)
      obtain ⟨k, ⟨hk, -⟩, -⟩ := τ.existsUnique_gauge τ' m g (fun c => by
        rw [hg c]
        group)
      exact Quotient.sound ((PathTransport.isIsomorphic_iff_gauge _ _).mpr ⟨k, hk⟩)
  · induction c using Quotient.inductionOn' with
    | _ β =>
      obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq m β
      exact ⟨Quotient.mk _ τ, congrArg Quotient.mk'' hτ⟩

end CatLib.HomotopyFinite
