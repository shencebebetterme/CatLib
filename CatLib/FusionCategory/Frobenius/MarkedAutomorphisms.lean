/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:56:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CuspInertia

/-! # Semilinear automorphisms of the two marked lines -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {σ : RingAut k} {α : RingAut N}

structure Semi (x : N) (α : RingAut N) (σ : RingAut k) : Prop where
  on_x : α x = x
  base : ∀ a, α (algebraMap k N a) = algebraMap k N (σ a)

namespace Semi
variable (a : Semi x α σ)

theorem inv (a : Semi x α σ) : Semi x α⁻¹ σ⁻¹ :=
  ⟨α.symm_apply_eq.mpr a.on_x.symm,fun d => α.symm_apply_eq.mpr (by
    rw [a.base,show σ (σ⁻¹ d) = d from σ.apply_symm_apply d])⟩

theorem left (a : Semi x α σ) (g : Γ k x) : Semi x (g.toRingEquiv * α) σ :=
  ⟨(congrArg g a.on_x).trans (fixes_x g),
   fun d => (congrArg g (a.base d)).trans (fixes_scalar g _)⟩

theorem mul {τ : RingAut k} {β : RingAut N} (a : Semi x α σ) (b : Semi x β τ) :
    Semi x (α*β) (σ*τ) :=
  ⟨(congrArg α b.on_x).trans a.on_x,fun d => (congrArg α (b.base d)).trans (a.base _)⟩

theorem geometric {β : RingAut N} (b : Semi x β (1 : RingAut k)) :
    ∃ g : Γ k x, g.toRingEquiv = β :=
  ⟨AlgEquiv.ofRingEquiv (f := β)
    (fun u => fixed_vars (g := β) (k := k) (z := pt x) b.base (fun _ => b.on_x) u.2),rfl⟩

theorem coset {β : RingAut N} (a : Semi x α σ) (b : Semi x β σ) :
    ∃ g : Γ k x, g.toRingEquiv * α = β := by
  obtain ⟨g,e⟩ := geometric (show Semi x (β * α⁻¹) (1 : RingAut k) by
    simpa only [mul_inv_cancel] using b.mul a.inv)
  exact ⟨g,by rw [e,inv_mul_cancel_right]⟩

def act (a : Semi x α σ) : Γ k x →* Γ k x :=
  MonoidHom.mk' (fun g => AlgEquiv.ofRingEquiv (f := α * g.toRingEquiv * α⁻¹) (fun u =>
    fixed_vars (z := pt x) (k := k) (g := α * g.toRingEquiv * α⁻¹)
      (fun d => by
        change α (g (α⁻¹ (algebraMap k N d))) = _
        rw [a.inv.base,fixes_scalar,a.base,show σ (σ⁻¹ d) = d from σ.apply_symm_apply d])
      (fun _ => show α (g (α⁻¹ x)) = x by rw [a.inv.on_x,fixes_x,a.on_x]) u.2)) (by
    intro g h
    apply AlgEquiv.ext
    intro u
    change α (g (h (α.symm u))) = α (g (α.symm (α (h (α.symm u)))))
    rw [α.symm_apply_apply])

theorem act_apply (a : Semi x α σ) (g : Γ k x) (z : N) :
    a.act g z = α (g (α.symm z)) := rfl

theorem act_equiv (a : Semi x α σ) (g : Γ k x) :
    (a.act g).toRingEquiv = α * g.toRingEquiv * α⁻¹ := rfl

theorem act_left (a : Semi x α σ) (d g : Γ k x) :
    (a.left d).act g = d * a.act g * d⁻¹ := by
  apply AlgEquiv.ext
  intro v
  rw [act_apply,AlgEquiv.mul_apply,AlgEquiv.mul_apply,act_apply]
  rfl

theorem continuous [Algebra.IsAlgebraic (Base k x) N] (a : Semi x α σ) : Continuous a.act :=
  krull_continuous _ (fun y =>
    (Affine.generic_locally_constant (K := Base k x) (α.symm y)).comp α)

theorem outside_act (a : Semi x α σ) (g : Γ k x) (h : g ∈ outside k x) :
    a.act g ∈ outside k x := by
  obtain ⟨R,c,u,v,r⟩ := h
  let B := R.comap α.symm.toRingHom
  have m (z : N) : α z ∈ B ↔ z ∈ R := by
    change α.symm (α z) ∈ R ↔ _
    rw [α.symm_apply_apply]
  refine ⟨B,fun d => ?_,?_,?_,?_⟩
  · change α⁻¹ (algebraMap k N d) ∈ R
    rw [a.inv.base]
    exact c _
  · rw [comap_unit,show α.symm.toRingHom x = x from a.inv.on_x]
    exact u
  · rw [comap_unit,map_sub,map_one,show α.symm.toRingHom x = x from a.inv.on_x]
    exact v
  have w : AtCusp R 1 g.toRingEquiv := ⟨r.1,fun z e => by rw [pow_one]; exact r.2 z e⟩
  have s := change_place (d := α) m w
  exact ⟨s.stable,fun z e => by simpa only [pow_one] using! s.power z e⟩

end Semi

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
