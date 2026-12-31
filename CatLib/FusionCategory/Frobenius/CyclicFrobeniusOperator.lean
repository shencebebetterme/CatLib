/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:18:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusExtension
public import CatLib.FusionCategory.Frobenius.CyclicImage

/-! # Integral powers of an intertwiner fixing a cyclic vector -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

variable {V G B : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Group B]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ B V} {u : (End ℂ V)ˣ}


def Spanning (ρ : Representation ℂ B V) (v : V) : Prop :=
  ∀ S : Submodule ℂ V, (∀ g, ρ g v ∈ S) → S = ⊤

variable {v : V}

theorem Spanning.pull {f : G →* B} (d : Surjective f) (h : Spanning ρ v) :
    Spanning (Companion.pull ρ f) v := by
  intro S s
  exact h S fun g => by obtain ⟨y,rfl⟩ := d g; exact s y

theorem fixed_zpow (e : u.val v = v) (n : ℤ) : (u^n).val v = v := by
  let H : Subgroup (End ℂ V)ˣ := {
    carrier := {a | a.val v = v}
    one_mem' := rfl
    mul_mem' := fun {a b} ha hb => show a.val (b.val v) = v from
      (congrArg a.val (show b.val v = v from hb)).trans ha
    inv_mem' := by
      intro a ha
      change a⁻¹.val v = v
      have h : a⁻¹.val (a.val v) = v := by rw [← End.mul_apply,← Units.val_mul,inv_mul_cancel]; rfl
      rwa [show a.val v = v from ha] at h }
  exact H.zpow_mem e n

variable [FiniteDimensional ℂ V]

theorem cyclic_bound {φ : B ≃* B} (h : PlaceBounded κ.toRingHom ρ)
    (s : Spanning ρ v) (e : u.val v = v)
    (i : ∀ a, u.val * ρ a = ρ (φ a) * u.val) :
    PlaceBounded κ.toRingHom ((Units.coeHom _).comp (zpowersHom _ u)) := by
  let T := (Units.coeHom _).comp (zpowersHom _ u)
  let S : Submodule ℂ V := {
    carrier := {x | PlaceBounded κ.toRingHom (fun n => T n x)}
    zero_mem' := by
      simp only [mem_ofPred_eq,map_zero]
      exact .const _
    add_mem' := by
      intro x y hx hy
      simp only [mem_ofPred_eq,map_add] at *
      exact hx.add hy
    smul_mem' := by
      intro c x hx
      simp only [mem_ofPred_eq,map_smul] at *
      exact hx.map (c • (LinearMap.id (M := V) (R := ℂ))) }
  have m : S = ⊤ := by
    apply s
    intro a
    choose g hg using fun n : Multiplicative ℤ => normal_powers (φ := φ) i n.toAdd a
    have z (n) : T n (ρ a v) = ρ (g n) v := by
      change (u ^ n.toAdd).val (ρ a v) = _
      rw [← End.mul_apply,hg n,End.mul_apply,fixed_zpow e]
    change PlaceBounded κ.toRingHom (fun n => T n (ρ a v))
    simp only [z]
    exact (h.map (LinearMap.applyₗ (R := ℂ) v)).comp g
  exact PlaceBounded.operator fun x => show x ∈ S from m.symm ▸ Submodule.mem_top

theorem cyclic_operator [TopologicalSpace B] [CompactSpace B] {φ : B ≃* B}
    (h : PlaceContinuous κ.toRingHom ρ) (s : Spanning ρ v) (e : u.val v = v)
    (i : ∀ a, u.val * ρ a = ρ (φ a) * u.val) :
    ∃ T : Representation ℂ ProInt V, PlaceContinuous κ.toRingHom T ∧ T frobenius = u.val := by
  obtain ⟨T,c,r⟩ := extend_bounded κ _ (cyclic_bound (φ := φ) h.bounded s e i)
  exact ⟨T,c,(DFunLike.congr_fun r (Multiplicative.ofAdd 1)).trans
    (congrArg Units.val (zpow_one u))⟩

end CatLib.Frobenius.External.Companion.Weights
