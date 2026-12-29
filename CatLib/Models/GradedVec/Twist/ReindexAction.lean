/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:28:24 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Permutation
public import CatLib.TensorCategory.Equivariantization.StrictAction

/-! # The regrading action on an invariant pointed model

For a group acting by automorphisms preserving the scalar associator,
pullback along the inverse gives a tensor action. A homogeneous line is
carried to the line of the prescribed degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.Permutation
open CategoryTheory CategoricalGroupAction GradedVec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k H : Type u} [Field k] [Group H] {ω : H → H → H → kˣ} (hω : IsAssociatorCocycle ω)
    {G : Type*} [Group G] (ρ : G →* MulAut H)
local notation "V" => TwistedGradedVec ω hω

abbrev translate (g : G) : V ⥤ V := permute hω (ρ g⁻¹)

theorem translate_one : translate hω ρ 1 = 𝟭 V := by
  rw [translate,inv_one,map_one,identity]

theorem translate_mul (g h : G) :
    translate hω ρ h ⋙ translate hω ρ g = translate hω ρ (g*h) := by
  rw [translate,translate,translate,comp,mul_inv_rev,map_mul]

@[instance_reducible] def action : CategoricalGroupAction G V :=
  ofStrict (translate hω ρ) (translate_one hω ρ) (fun g h => (translate_mul hω ρ g h).symm)

@[instance_reducible] def tensor
    (inv : ∀ g a b c, ω (ρ g a) (ρ g b) (ρ g c) = ω a b c) :
    letI := action hω ρ
    TensorGroupAction k G V := by
  let (g : G) : (translate hω ρ g).Monoidal := (monoidal hω hω (ρ g⁻¹) (inv g⁻¹)).choose
  have t (g : G) := (monoidal hω hω (ρ g⁻¹) (inv g⁻¹)).choose_spec
  have z : translate hω ρ 1 ⋙ translate hω ρ 1 = translate hω ρ 1 :=
    (translate_mul hω ρ 1 1).trans (by rw [one_mul])
  exact tensorOfStrict (translate hω ρ) (translate_one hω ρ) (translate_mul hω ρ) k
    (monoidal_idempotent _ z
      (comp_monoidal hω _ _ _ (by simp) (t 1) (t 1) (t 1) z))
    (fun g h => comp_monoidal hω _ _ _ (by rw [mul_inv_rev,map_mul])
      (t h) (t g) (t (g*h)) _)

theorem act_line (g : G) (a : H) :
    letI := action hω ρ
    Nonempty ((act V g).obj (line k a) ≅ line k (ρ g a)) := by
  have iso := line_iso hω (ρ g⁻¹) (ρ g a)
  rw [show ρ g⁻¹ (ρ g a) = a by simp] at iso
  exact iso

end CatLib.TwistedGradedVec.Permutation
