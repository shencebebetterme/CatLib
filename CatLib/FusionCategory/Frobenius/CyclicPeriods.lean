/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:04:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActivePeriods

/-! # A braid criterion for the cyclicity identity (4.3) in §4.3 -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]


open groupCohomology Boundary Sphere
variable {J' : Type*} [Fintype J'] (τ : I ≃ J') {n r : ℕ} {w : Fin n → J'}
    (t : BraidingTwist C) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)

local notation "c" => content w ∘ τ
local notation "A" => Rep.of σ.dual
local notation "f" => standard τ r (w := w)


variable (L : ∀ a b d e h, Entry F t (content w ∘ τ) σ (standard τ r a b d e h) a b d e)
    (hr : 0 < r)

open Spelling

def input (p : Partition c) :=
  (L _ _ _ _ p.active).toFiber (chosen p.first) (chosen p.second) (chosen p.third) (chosen p.last)

/-- A path implementing one change of starting slot. The two endpoint
twists may be corrected by arbitrary commuting finite frames. -/
def RotationPaths : Prop :=
  ∀ p : Partition c, ∃ a u v : Colored r w,
    Four.Exchange (p.loop τ) ((p.turn τ).loop τ) a u v ∧
    ∀ z, input F τ t σ L (p.turn τ)
      (z ≫ Spelling.cycle F (chosen p.first) (chosen p.second) (chosen p.third) (chosen p.last)) =
        σ a (input F τ t σ L p z)

theorem cyclic_of_paths (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (paths : RotationPaths F τ t σ L) (N : Normalizations τ σ) (rev : Reversible τ σ N)
    (b' : cocycles₁ A) :
    PositiveCyclic F c t.toPivotal (samples F τ t σ L hr N b') := by
  intro a b d e h z
  let p : Partition c := ⟨a,b,d,e,h⟩
  let q := q4 F (chosen a) (chosen b) (chosen d) (chosen e)
  let := FusionCategory.projective ℂ (𝟙_ C)
  obtain ⟨x,rfl⟩ : ∃ x, x ≫ q = z :=
    ⟨Projective.factorThru z q,Projective.factorThru_comp _ _⟩
  obtain ⟨g,u,v,hg,act⟩ := paths p
  have eq := LinearMap.congr_fun (rev p g u v hg b') (σ g (input F τ t σ L p x))
  change (N a b d e h).period (restrict b' (p.loop τ))
    (σ g⁻¹ (σ g (input F τ t σ L p x))) +
    (N e a b d (p.turn τ).active).period (restrict b' ((p.turn τ).loop τ))
      (σ g (input F τ t σ L p x)) = 0 at eq
  rw [Representation.inv_self_apply,← act] at eq
  unfold samples q
  rw [dite_eq_left h,dite_eq_left (show Active c e a b d from (p.turn τ).active),cycle_shift F _ _ _ _ t ht,
    Entry.evaluate,Entry.evaluate]
  exact eq

theorem cyclic_choices [FiniteDimensional ℂ V] (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (ss : SliceSemisimple τ σ) (paths : RotationPaths F τ t σ L) :
    ∃ N : Normalizations τ σ, ∀ b' : cocycles₁ A,
    PositiveCyclic F c t.toPivotal (samples F τ t σ L hr N b') := by
  obtain ⟨N,hN⟩ := reversible τ σ hr ss
  exact ⟨N,cyclic_of_paths F τ t σ L hr ht paths N hN⟩

end CatLib.Frobenius.Disk
