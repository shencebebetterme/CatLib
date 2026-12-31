/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:58:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VerticalSeparation
public import CatLib.FusionCategory.Frobenius.OrbitEtale

/-! # Étale invariant subrings in a field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}

variable {D S : Subring N} (s : Stable ρ S) (le : D ≤ S)
    (eq : S ⊓ invariants ρ = D) (u : UnramifiedAt ρ S)

include s u

theorem UnramifiedAt.free :
    let _ := MulSemiringAction.compHom S s.action
    FreeAction.Free G S := by
  intro _ L _ ψ g h
  exact u L ψ g fun a b e => by
    rw [show b = s.action g a from Subtype.ext e.symm]
    exact (h a).symm

include le eq

theorem UnramifiedAt.galois :
    let _ := (Subring.inclusion le).toAlgebra
    let _ := MulSemiringAction.compHom S s.action
    IsGaloisGroup G D S := by
  let _ := (Subring.inclusion le).toAlgebra
  let _ := MulSemiringAction.compHom S s.action
  constructor
  · constructor
    intro g h e
    apply inv_mul_eq_one.mp
    exact u.free s N S.subtype _ (fun x => congrArg Subtype.val (by
      rw [mul_smul,← e,inv_smul_smul]))
  · constructor
    intro g d a
    have m : d.val ∈ invariants ρ := (show D ≤ invariants ρ by rw [← eq]; exact inf_le_right) d.2
    apply Subtype.ext
    change ρ g (d.val * a.val) = d.val * ρ g a.val
    rw [map_mul,m g]
  constructor
  intro a h
  have m : a.val ∈ D := by
    rw [← eq]
    exact ⟨a.2,fun g => congrArg Subtype.val (h g)⟩
  exact ⟨⟨_,m⟩,rfl⟩

theorem UnramifiedAt.etale [Finite G] :
    let _ := (Subring.inclusion le).toAlgebra
    Module.Finite D S ∧ Algebra.Etale D S := by
  let _ := (Subring.inclusion le).toAlgebra
  let _ := MulSemiringAction.compHom S s.action
  let _ := Fintype.ofFinite G
  have : FaithfulSMul D S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subring.inclusion_injective le)
  have := u.galois s le eq
  exact FreeAction.etale (u.free s)

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
