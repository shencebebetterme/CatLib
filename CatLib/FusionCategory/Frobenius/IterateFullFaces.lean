/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:24:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TransportFullFaces

/-! # Iterating the common conjugation and pulling back cocycles -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

open ArtinBraid Disk.Cuts Sphere Blocks External
variable {n r ℓ p i j : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

local notation "Γ" => GroupOf r n
local notation "ι" => External.Companion.incl (Ordered r n)

open Boundary groupCohomology

/-- The same conjugator works for any closed subgroup containing the
given face. This makes the property stable under composition. -/
def Carries (α : Γ →* Γ) : Prop :=
  ∀ u : Face n, ∃ g : Γ, ∀ L : Subgroup Γ, IsClosed (L : Set Γ) →
    u.branch r ≤ L.comap ι → ∀ y ∈ u.branch r, g * α (ι y) * g⁻¹ ∈ L

variable {α β : GroupOf r n →* GroupOf r n}

theorem Carries.comp (h : Carries α) (c : Continuous α) (k : Carries β) :
    Carries (α.comp β) := by
  intro u
  obtain ⟨g,t⟩ := h u
  obtain ⟨x,m⟩ := k u
  refine ⟨g * α x,fun L cl le y hy => ?_⟩
  let q := (MulAut.conj g).toMonoidHom.comp α
  have a : Continuous q := (continuous_const.mul c).mul continuous_const
  have e : g * α (x * β (ι y) * x⁻¹) * g⁻¹ ∈ L :=
    m (L.comap q) (cl.preimage a) (fun z hz => t L cl le z hz) y hy
  simpa only [MonoidHom.comp_apply,map_mul,map_inv,mul_inv_rev,mul_assoc] using e

theorem Testing.carries (t : Testing κ p r n D f σ) (h : NaturalReorders σ) (k : ℕ) :
    Carries (Pencil.power σ.toMonoidHom k) := by
  induction k with
  | zero =>
    intro u
    refine ⟨1,fun L _ le y hy => ?_⟩
    rw [Pencil.power_iterate,iterate_zero_apply,one_mul,inv_one,mul_one]
    exact le hy
  | succ k ih =>
    have e : Pencil.power σ.toMonoidHom (k+1) =
        σ.toMonoidHom.comp (Pencil.power σ.toMonoidHom k) := by
      apply MonoidHom.ext
      intro x
      rw [Pencil.power_iterate,MonoidHom.comp_apply,Pencil.power_iterate,iterate_succ_apply']
    rw [e]
    exact Carries.comp (t.transport_faces h) σ.continuous ih

variable {B : cocycles₁ (Rep.of ρ)}

theorem Carries.pull (h : Carries α) (c : PlaceContinuous κ.toRingHom ρ)
    (l : PlaceContinuous κ.toRingHom (fun x => (B x : V))) (s : OnFaces (restrict B ι)) :
    OnFaces (restrict B (α.comp ι)) := by
  intro u
  obtain ⟨v,m⟩ := s u
  obtain ⟨g,t⟩ := h u
  let L := (MulAction.stabilizer (Equiv.Perm (Rep.of ρ)) v).comap (AffineImage.transform B)
  have iff (x) : x ∈ L ↔ ρ x v - B x = v := Iff.rfl
  have cl : IsClosed (L : Set Γ) :=
    ((c.map (LinearMap.applyₗ v)).sub l).closed_equal (.const v)
  have le : u.branch r ≤ L.comap ι := by
    intro y hy
    apply (iff _).mpr
    rw [← show ρ (ι y) v - v = B (ι y) from m ⟨y,hy⟩,sub_sub_cancel]
  refine ⟨ρ g⁻¹ (v + B g),fun y => ?_⟩
  let x := α (ι y.val)
  have e : ρ (g*x*g⁻¹) v - B (g*x*g⁻¹) = v := (iff _).mp (t L cl le y.val y.property)
  exact pull_primitive B (g := g) (x := x) (y := g*x*g⁻¹) (v := v)
    (by rw [inv_mul_cancel_right]) (sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp e).trans (add_comm _ _)))

end Association

end CatLib.Frobenius.Growth
