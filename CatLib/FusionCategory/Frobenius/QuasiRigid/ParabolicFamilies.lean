/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:36:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.ComplexFamilies

/-! # Parabolic rigidity at a generic complex point

A coboundary on each marked cyclic subgroup can be tested at its generator. The resulting detection problem is constructible in the generator matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000

open Axes Module Growth.Torus groupCohomology External Filter
variable {G D J : Type} [Group G] [Group.FG G] [Fintype D] [DecidableEq D] {S : Set G}

section
variable {V I Ω : Type} [AddCommGroup V] [Module ℂ V]
    {x : Ω → I → ℂ} {R : Ω → Representation ℂ G V}

omit [Group.FG G] in
theorem parabolic_iff_detection (ρ : Representation ℂ G V) :
    Parabolic S (Rep.of ρ) ↔ Detection (fun j : S => ({j.val} : Set G)) ρ := by
  constructor
  · intro h b a
    apply h b
    intro g hg
    obtain ⟨v,hv⟩ := a ⟨g,hg⟩
    exact ⟨v,(hv g rfl).symm⟩
  intro h b a
  apply h b
  intro j
  obtain ⟨v,hv⟩ := a j j.2
  exact ⟨v,by rintro g (rfl : g = j.val); exact hv.symm⟩

variable [Axes V] [FiniteDimensional ℂ V]

omit [Group.FG G] [FiniteDimensional ℂ V] in
theorem Action.linHom (h : Action x R) : Action x (fun z => (R z).linHom (R z)) := by
  intro g
  exact Family.hom fun f hf => Family.hom fun v hv => (h g).app (hf.app ((h g⁻¹).app hv))

theorem Action.parabolic [Finite S] (h : Action x R) (z) :
    ∀ᶠ w in around x z,
      Parabolic S (Rep.of ((R w).linHom (R w))) ↔ Parabolic S (Rep.of ((R z).linHom (R z))) := by
  simp only [parabolic_iff_detection]
  exact h.linHom.detection _ z

end

namespace GenericPoint
variable {A : Subalgebra ℂ (J → ℂ)} {f : A →+* ℂ} (B : MRep G D A)

theorem parabolic [Finite S] (u : Injective f)
    (rig : ∀ j, let R := linear (scalar (specialize A j) B); Parabolic S (Rep.of (R.linHom R))) :
    let R := linear (scalar f B)
    Parabolic S (Rep.of (R.linHom R)) := by
  have a : Action encode (linear (G := G) (D := D)) := generator_action id
  obtain ⟨j,hj⟩ := attains (encode B) u encode (scalar f B) (fun j => scalar (specialize A j) B)
    (encode_scalar f) (fun _ => encode_scalar _) (a.parabolic (S := S) _)
  exact hj.mp (rig j)

end GenericPoint

end CatLib.Frobenius.Deformation
