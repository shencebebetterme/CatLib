/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:39:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TransverseOrder
public import CatLib.FusionCategory.Frobenius.FractionSamples

/-! # Extending paths on a covering space to the function field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}

variable {Z T N : Type} [TopologicalSpace Z] [CommRing T] [Field N]

def observe (v : Filter α) (u : Ultrafilter β) (q : T →+* C(Z,ℂ))
    (γ : α → β → C(I,Z)) : T →+* Samples v u :=
  (Germ.coeRingHom v).comp (RingHom.pi fun i =>
    (curve u).comp (RingHom.pi fun j =>
      (ContinuousMap.compRightAlgHom ℂ ℂ (γ i j)).toRingHom.comp q))

theorem observe_apply (v : Filter α) (u : Ultrafilter β) (q : T →+* C(Z,ℂ))
    (γ : α → β → C(I,Z)) (a : T) :
    observe v u q γ a = Germ.coeRingHom v (fun i =>
      curve u (fun j => (q a).comp (γ i j))) := rfl

variable {q : T →+* C(Z,ℂ)} {γ : α → β → C(I,Z)} {j : T →+* N}
    {φ : N →+* Samples v u}

theorem loop_of_endpoints (fr : Fractions j) (ext : ∀ a, φ (j a) = observe v u q γ a)
    {x : N} (ends : ∀ a b, x * j b = j a →
      ∀ᶠ i in v, ∀ᶠ l in (u : Filter β),
        q a (γ i l 0) * q b (γ i l 1) = q a (γ i l 1) * q b (γ i l 0)) :
    Loop (φ x) := by
  obtain ⟨a,b,n,e⟩ := fr x
  have h : φ x * observe v u q γ b = observe v u q γ a := by rw [← ext,← ext,← map_mul,e]
  have k : φ (j b)⁻¹ * observe v u q γ b = 1 := by rw [← ext,← map_mul,inv_mul_cancel₀ n,map_one]
  obtain ⟨y,hy⟩ := germ_surj _ (φ x)
  obtain ⟨z,hz⟩ := germ_surj _ (φ (j b)⁻¹)
  rw [← hy] at h ⊢
  rw [← hz] at k
  have r : ∀ᶠ i in v, y i * curve u (fun l => (q b).comp (γ i l)) =
      curve u (fun l => (q a).comp (γ i l)) := Germ.coe_eq.mp h
  have s : ∀ᶠ i in v, z i * curve u (fun l => (q b).comp (γ i l)) = 1 := Germ.coe_eq.mp k
  apply Germ.liftPred_coe.mpr
  filter_upwards [r,s,ends a b e] with i r s t
  obtain ⟨d,l⟩ := germ_surj _ (y i)
  obtain ⟨c,m⟩ := germ_surj _ (z i)
  rw [← l] at r ⊢
  rw [← m] at s
  have r' : ∀ᶠ a' in (u : Filter β), d a' * (q b).comp (γ i a') = (q a).comp (γ i a') :=
    Germ.coe_eq.mp r
  have s' : ∀ᶠ a' in (u : Filter β), c a' * (q b).comp (γ i a') = 1 := Germ.coe_eq.mp s
  apply Germ.liftPred_coe.mpr
  filter_upwards [r',s',t] with l r s t
  have nz (a') : q b (γ i l a') ≠ 0 := by
    have eq : c l a' * q b (γ i l a') = 1 := DFunLike.congr_fun s a'
    exact right_ne_zero_of_mul_eq_one eq
  have eq (a') : d l a' * q b (γ i l a') = q a (γ i l a') := DFunLike.congr_fun r a'
  apply mul_right_cancel₀ (mul_ne_zero (nz 0) (nz 1))
  rw [← mul_assoc,eq,t,← eq 1,mul_right_comm,mul_assoc]

theorem loop_of_closed (fr : Fractions j) (ext : ∀ a, φ (j a) = observe v u q γ a)
    (closed : ∀ᶠ i in v, ∀ᶠ l in (u : Filter β), γ i l 0 = γ i l 1) :
    ∀ x, Loop (φ x) := by
  intro x
  apply loop_of_endpoints fr ext
  intro a b _
  exact closed.mono fun i h => h.mono fun l e => by rw [e]

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
