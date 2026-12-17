/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:57:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TablePeriods
public import CatLib.FusionCategory.Frobenius.PositivePentagon

/-! # The two relations on the central four- and five-point chambers -/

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
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]


open groupCohomology Boundary Sphere

variable (t : BraidingTwist C) (c : I → ℕ)
    {r : ℕ} {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V)

variable (p : PivotalStructure C) (hr : 0 < r)

def PositiveCyclic (u : FieldFour F) : Prop :=
  ∀ a b d e, Active c a b d e →
    ∀ v, u a b d e v + u e a b d (shift F a b d e p v) = 0

theorem cyclic_of_positive (u : FieldFour F) (supp : Supported F c u)
    (cyc : PositiveCyclic F c p u) : Cyclic F p u := by
  intro a b d e v
  by_cases h : Active c a b d e
  · exact cyc _ _ _ _ h v
  have h' : ¬ Active c e a b d := by
    rintro ⟨he,ha,hb,hd,eq⟩
    exact h ⟨ha,hb,hd,he,eq.trans (by ac_rfl)⟩
  rw [supp a b d e h,supp e a b d h',LinearMap.zero_apply,LinearMap.zero_apply,zero_add]

namespace Table
variable {F t c σ} {D : Clutching (Ordered r)} {n : ℕ} {base : Ordered r n →* G}
    (L : Table F t c σ D base)

omit [HasBiproduct F] in
theorem supported (N : L.Choices) (b : cocycles₁ (Rep.of σ.dual)) :
    Supported F c (L.values hr N b) := fun _ _ _ _ h => dite_eq_right h

/-- Both identities are imposed only in the original content and only
on nonempty disks. -/
def Chambers : Prop :=
  ∀ b : cocycles₁ (Rep.of σ.dual), ∃ N : L.Choices,
    PositiveCyclic F c p (L.values hr N b) ∧
    PositivePentagon F p c (L.values hr N b)

theorem coherent_of_chambers (h : L.Chambers p hr) : L.Coherent p hr := by
  intro b
  obtain ⟨N,cyc,hp⟩ := h b
  have supp := L.supported hr N b
  exact ⟨N,pentagon_of_positive F p c _ supp (cyclic_of_positive F c p _ supp cyc) hp⟩

end Table
end CatLib.Frobenius.Disk
