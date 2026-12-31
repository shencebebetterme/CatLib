/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:48:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalLayer

/-! # Triviality of vertical inertia on the common configuration cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Mixed IsLocalRing
variable {M} {N : Type} [Field N] [Algebra ℂ N]
    {V : ValuationSubring ℂ} {W : ValuationSubring N}
namespace FieldData
variable (F : FieldData M N) (s : ∀ b : B, algebraMap B ℂ b ∈ V) (r : Gauss V W F.z)

include s r

theorem bounded_layer (a : S') : F.fromLayer a ∈ Mixed.bounded F.orderedAction W := by
  refine bounded_iff.mpr fun g => ?_
  rw [orderedAction,MonoidHom.comp_apply,F.layer_action]
  exact F.layer_bounded s r _

variable [Fact p.Prime] [CharP (ResidueField V) p] (cop : ¬ p ∣ m)
include cop

theorem vertical_power (g : M.ordered)
    (t : ∀ z ∈ Mixed.bounded F.orderedAction W, W.valuation (F.orderedAction g z - z) < 1) :
    M.a g.val = 1 := by
  have := r.characteristic (p := p)
  let ψ := (residue W).comp (F.fromLayer.codRestrict W.toSubring (F.layer_bounded s r))
  have ne : (m:ResidueField W) ≠ 0 := fun h => cop ((CharP.cast_eq_zero_iff _ p _).mp h)
  have eq : Inert ψ (M.a g.val).val := by
    intro x
    unfold ψ
    rw [RingHom.comp_apply,RingHom.comp_apply,← sub_eq_zero,← map_sub,residue_eq_zero_iff,
      W.valuation_lt_one_iff]
    change W.valuation (F.fromLayer ((M.a g.val).val x) - F.fromLayer x) < 1
    rw [← F.layer_action]
    exact t _ (F.bounded_layer s r x)
  obtain ⟨u,e⟩ := F.ordered_layer g
  rw [← e] at eq
  exact Subtype.ext (e.symm.trans (P.layer.free _ ne ψ u eq))

theorem vertical [Infinite (ResidueField V)] : Distinct F.orderedAction W := by
  have := r.characteristic (p := p)
  have := F.galois.algebraic
  apply distinct_of_power (p := p) F.galois.faithful
    (r.scales F.galois.constants) (r.constants F.galois.constants)
  intro g t
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  let a : M.a.ker := ⟨g.val,F.vertical_power s r cop g t⟩
  refine ⟨Nat.card M.a.ker,Subtype.ext ?_,M.joint.prime⟩
  exact congrArg (fun b : M.a.ker => b.val) (show a ^ Nat.card M.a.ker = 1 from pow_card_eq_one')

theorem vertical_free [Infinite (ResidueField V)] :
    UnramifiedAt F.orderedAction (Mixed.bounded F.orderedAction W) :=
  (F.vertical s r cop).free (r.constants F.galois.constants)

end FieldData

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
