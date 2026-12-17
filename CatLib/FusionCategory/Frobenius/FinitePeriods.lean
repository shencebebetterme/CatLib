/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:39:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskPentagon

/-! # Testing period matching with finite disks -/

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
local notation "T" => total (⨁ F)
local notation "P" => IndTensor.pair

open groupCohomology Boundary Sphere

variable (p : PivotalStructure C) (t : BraidingTwist C) (c : I → ℕ)

/-- Homogeneous tests can use finite invariant tensors throughout. -/
theorem localPeriod (u : FieldFour F) (hp : Pentagon F p u) (hs : SeparateZero F u) :
    ∃ ξ : LocalPeriod F p c, ∀ a b d e v, ξ.value (putFour F a b d e v) = u a b d e v := by
  obtain ⟨ξ,hξ,_⟩ := assembleFour F u
  have hz := (pentagon_iff F p u ξ hξ).mp hp
  have hker : separate F ≤ LinearMap.ker ξ := by
    apply Submodule.span_le.mpr
    rintro x ⟨a,b,d,e,rfl⟩
    exact test_separate F u hs ξ hξ a b d e
  exact ⟨⟨ξ,fun v _ => LinearMap.congr_fun hz v,fun _ _ h => hker h⟩,hξ⟩

def idx {n : ℕ} (w : Fin n → I) : Index I :=
  ⟨n,content w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩

variable {r : ℕ} {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) (f : Ordered r 4 →* G)

/-- Finite data on one four-point restriction. The class is compared
on the four actual coinvariant pieces. -/
def OnDisks (b' : cocycles₁ (Rep.of σ.dual)) (u : FieldFour F) : Prop :=
  ∃ (n m l j : ℕ) (a : Fin n → I) (b : Fin m → I) (d : Fin l → I) (e : Fin j → I)
    (z : V ≃ₗ[ℂ] (𝟙_ C ⟶ fourSource F a b d e)),
    c = content a + content b + content d + content e ∧
    (∀ v, z (σ (f (Four.zero r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ middle t (word F a) (word F b) (word F d) (word F e)) ≫ (fourSystem F a b d e).quotient) ∧
    (∀ v, z (σ (f (Four.one r)) v) ≫ (fourSystem F a b d e).quotient =
      (z v ≫ first t (word F a) (word F b) (word F d) (word F e)) ≫ (fourSystem F a b d e).quotient) ∧
    ∃ N : Four.Normalization (pull (Rep.of σ.dual) f), ∀ v,
      u (idx a) (idx b) (idx d) (idx e) (z v ≫ (fourSystem F a b d e).quotient) =
        N.period (restrict b' f) v

variable (D : Clutching (Ordered r)) {n : ℕ} (base : Ordered r n →* G)

/-- No ind-objects or Hochschild cohomology in these period obligations. -/
def FinitePeriods : Prop :=
  ∀ b : cocycles₁ (Rep.of σ.dual), ∃ u : FieldFour F,
    Pentagon F p u ∧ SeparateZero F u ∧
    ∀ f : Ordered r 4 →* G, Slice D base f → OnDisks F t c σ f b u

theorem matching (h : FinitePeriods F p t c σ D base) :
    Matching F p t c σ D base := by
  intro b'
  obtain ⟨u,hp,hs,hd⟩ := h b'
  obtain ⟨ξ,hξ⟩ := localPeriod F p c u hp hs
  refine ⟨ξ,?_⟩
  intro f hf
  obtain ⟨n,m,l,j,a,b,d,e,z,hc,h₀,h₁,N,hN⟩ := hd f hf
  subst c
  refine ⟨chart F a b d e p t σ f z h₀ h₁,?_⟩
  apply match_pieces F a b d e p t σ f z h₀ h₁ b' ξ.value N
  intro v
  exact (hξ (idx a) (idx b) (idx d) (idx e) _).trans (hN v)

end CatLib.Frobenius.Disk
