/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1166.
-/
module

public import CatLib.Topology.Covering.Gauge
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.NatIso

@[expose] public section

/-! # Holonomy and gauge equivalence of transports

The gauge transformations are precisely the natural isomorphisms. On a path connected
base their values are determined by a single component. The possible values at the
base point are precisely the conjugacies between the corresponding holonomies.
-/

open CategoryTheory MulOpposite

namespace PathTransport

variable {X G : Type*} [TopologicalSpace X] [Group G] (τ τ' : PathTransport X G)

theorem isIsomorphic_iff_gauge : IsIsomorphic τ τ' ↔ ∃ k : X → G, τ' = τ.gauge k := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun x => unop (e.hom.app ⟨x⟩), ext' fun {a b} γ => ?_⟩
    have h : τ.along γ * unop (e.hom.app ⟨b⟩) = unop (e.hom.app ⟨a⟩) * τ'.along γ :=
      congrArg unop (e.hom.naturality (show FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b
        from Path.Homotopic.Quotient.mk γ))
    rw [gauge_along, mul_assoc, h, inv_mul_cancel_left]
  · rintro ⟨k, rfl⟩
    refine ⟨NatIso.ofComponents (fun x => asIso
      (show τ.obj x ⟶ (τ.gauge k).obj x from op (k x.as))) ?_⟩
    intro x y γ
    change op (k y.as) * τ.map γ = op ((k x.as)⁻¹ * unop (τ.map γ) * k y.as) * op (k x.as)
    rw [← op_mul, mul_assoc ((k x.as)⁻¹), mul_inv_cancel_left, op_mul, op_unop]

/-- Loop holonomy in the group rather than its opposite. -/
noncomputable def holonomyHom (x : X) : FundamentalGroup X x →* G where
  toFun c := (unop (τ.map c.asHom))⁻¹
  map_one' := by
    change (unop (τ.map (𝟙 (FundamentalGroupoid.mk x))))⁻¹ = 1
    rw [τ.map_id, SingleObj.id_as_one, unop_one, inv_one]
  map_mul' c c' := by
    change (unop (τ.map (c'.asHom ≫ c.asHom)))⁻¹ = _
    rw [τ.map_comp, SingleObj.comp_as_mul, unop_mul, mul_inv_rev]

theorem holonomyHom_gauge (k : X → G) (x : X) (c : FundamentalGroup X x) :
    (τ.gauge k).holonomyHom x c = (k x)⁻¹ * τ.holonomyHom x c * k x := by
  change ((k x)⁻¹ * unop (τ.map c.asHom) * k x)⁻¹ = (k x)⁻¹ * (unop (τ.map c.asHom))⁻¹ * k x
  group

variable [PathConnectedSpace X]

/-- Every based representation gives a transport with that exact holonomy. -/
theorem exists_holonomyHom_eq (x : X) (γ : FundamentalGroup X x →* G) :
    ∃ τ : PathTransport X G, τ.holonomyHom x = γ := by
  let β : FundamentalGroup X x →* Gᵐᵒᵖ := (MulEquiv.inv' G).toMonoidHom.comp γ
  let s := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)
  let c := loopValue β s
  refine ⟨(ofMonoidHom β).gauge fun _ => c, MonoidHom.ext fun p => ?_⟩
  rw [holonomyHom_gauge]
  change c⁻¹ * (loopValue β (s.trans (p.asHom.trans s.symm)))⁻¹ * c = γ p
  rw [loopValue_trans, loopValue_trans, loopValue_symm]
  change c⁻¹ * (c * ((γ p)⁻¹ * c⁻¹))⁻¹ * c = γ p
  group

/-- A given conjugacy extends uniquely to a gauge transformation. -/
theorem existsUnique_gauge (x : X) (g : G)
    (h : ∀ c, τ'.holonomyHom x c = g⁻¹ * τ.holonomyHom x c * g) :
    ∃! k : X → G, τ' = τ.gauge k ∧ k x = g := by
  let p : ∀ y, Path x y := fun y => PathConnectedSpace.somePath x y
  let k := fun y => (τ.along (p y))⁻¹ * g * τ'.along (p y)
  have hc (l : Path x x) : τ'.along l = g⁻¹ * τ.along l * g := by
    have hl : (τ'.along l)⁻¹ = g⁻¹ * (τ.along l)⁻¹ * g :=
      h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
    rw [← inv_inv (τ'.along l), hl]
    group
  refine ⟨k, ⟨ext' fun {a b} l => ?_, ?_⟩, ?_⟩
  · have he := hc (((p a).trans l).trans (p b).symm)
    simp only [along_trans, along_symm] at he
    rw [gauge_along]
    dsimp [k]
    have hh : τ'.along l = (τ'.along (p a))⁻¹ *
        (τ'.along (p a) * τ'.along l * (τ'.along (p b))⁻¹) * τ'.along (p b) := by group
    rw [hh, he]
    group
  · dsimp [k]
    rw [hc]
    group
  · rintro k' ⟨he, hk⟩
    funext y
    dsimp [k]
    rw [he, gauge_along, hk]
    group

end PathTransport
