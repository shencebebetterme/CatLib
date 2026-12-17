/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:48:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GluingTransport

/-! # Using the same section on every four-disk partition -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere Disk
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (S : Sections (Rep.of σ.dual) r) (ss : SliceSemisimple τ σ)
    (N : Normalizations τ σ)

local notation "A" => Rep.of σ.dual
local notation "c" => content w ∘ τ


def Adapted : Prop :=
  ∀ a b d e h, ∀ q : cocycles₁ A,
    (N a b d e h).period (restrict q (standard τ r a b d e h)) =
      (S.form _ (ss a b d e h)).value (restrict q (standard τ r a b d e h))

theorem adapt [FiniteDimensional ℂ V] (hr : 0 < r) :
    ∃ N, Adapted τ σ S ss N := by
  have H (a b d e : Index I) (h : Active c a b d e) :
      ∃ M : Four.Normalization (pull A (standard τ r a b d e h)),
      ∀ q : cocycles₁ A, M.period (restrict q (standard τ r a b d e h)) =
        (S.form _ (ss a b d e h)).value (restrict q (standard τ r a b d e h)) := by
    let : FiniteDimensional ℂ (pull A (standard τ r a b d e h)) :=
      inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ V))
    obtain ⟨M,hM⟩ := (S.form _ (ss a b d e h)).normalization hr (ss a b d e h) (S.natural A _ _)
    exact ⟨M,fun _ => hM _⟩
  choose M hM using H
  exact ⟨M,hM⟩

variable {τ σ S ss N}

theorem Adapted.reversible (H : Adapted τ σ S ss N) (hr : 0 < r) :
    Reversible τ σ N := by
  intro p a u v ex q
  have h := S.exchange q (ss _ _ _ _ p.active) (ss _ _ _ _ (p.turn τ).active) hr ex
    (N _ _ _ _ p.active) (H _ _ _ _ p.active q)
  unfold Partition.loop
  rw [H,H]
  exact h

theorem Adapted.read (H : Adapted τ σ S ss N) {a : Chart n} {ω : Integral (Rep.of σ.dual) Flag}
    (h : Gluing A S a ω) {s x y : Diagonal} (e : Edge s x y)
    {q : cocycles₁ (Rep.of σ.dual)} {z : V} {t : ℂ}
    (ht : Reads τ σ N q z (turn r w a x) (turn r w a y) t) :
    t = ω.segment {s,x} {s,y} q z := by
  obtain ⟨p,g,h₀,h₁,rfl⟩ := ht
  have eq := h.transport e (p.loop τ) (ss _ _ _ _ p.active) g h₀ h₁ q
  have he := LinearMap.congr_fun eq (σ g z)
  change ω.segment {s,x} {s,y} q (σ g⁻¹ (σ g z)) = _ at he
  rw [Representation.inv_self_apply] at he
  rw [H]
  exact he.symm

end CatLib.Frobenius.Hodge
