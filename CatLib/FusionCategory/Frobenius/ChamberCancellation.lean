/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:49:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdaptedSection
import Mathlib.Tactic.FinCases

/-! # The pentagon from functorial closed representatives -/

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


namespace Polygon

abbrev P : Diagonal := (0,2)
abbrev Q : Diagonal := (1,4)
abbrev R : Diagonal := (0,3)
abbrev S₀ : Diagonal := (2,4)
abbrev T : Diagonal := (1,3)

theorem side0 : Edge S₀ P Q := by
  constructor <;> simp only [diagonal,crosses] <;> decide

theorem side1 : Edge T R Q := by
  constructor <;> simp only [diagonal,crosses] <;> decide

theorem side2 : Edge P R S₀ := by
  constructor <;> simp only [diagonal,crosses] <;> decide

theorem side3 : Edge Q T S₀ := by
  constructor <;> simp only [diagonal,crosses] <;> decide

theorem side4 : Edge R T P := by
  constructor <;> simp only [diagonal,crosses] <;> decide

theorem cancel {G : Type} [Group G] {B : Rep.{0} ℂ G} (ω : Integral B Flag)
    (b : cocycles₁ B) :
    ω.segment {S₀,P} {S₀,Q} b - ω.segment {T,R} {T,Q} b +
      ω.segment {P,R} {P,S₀} b - ω.segment {Q,T} {Q,S₀} b +
      ω.segment {R,T} {R,P} b = 0 := by
  have exch (i j : Diagonal) : ({i,j} : Flag) = {j,i} := by
    ext
    simp [or_comm]
  rw [exch S₀ P,exch S₀ Q,exch T R,exch T Q,exch R P]
  rw [ω.potential ∅ {P,S₀} {Q,S₀},ω.potential ∅ {R,T} {Q,T},
    ω.potential ∅ {P,R} {P,S₀},ω.potential ∅ {Q,T} {Q,S₀},ω.potential ∅ {R,T} {P,R}]
  abel

def chart (a : GroupOn n) (i j k l : ℕ) (hi : 0 < i) (hj : i < j)
    (hk : j < k) (hl : k < l) (hn : l < n) : Chart n where
  braid := a
  cut := ![i,j,k,l,n]
  positive := hi
  ordered := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> omega
  bound := le_rfl

end Polygon

open Polygon
variable {τ σ S ss N}

theorem Adapted.five (h : Adapted τ σ S ss N)
    (forms : ∀ a : Chart n, ∃ ω : Integral (Rep.of σ.dual) Flag, Gluing A S a ω)
    (b : cocycles₁ (Rep.of σ.dual)) : FiveCuts τ σ N b := by
  intro a i j k l hi hj hk hl hn L z t0 t1 t2 t3 t4 h0 h1 h2 h3 h4
  obtain ⟨ω,hω⟩ := forms (chart a i j k l hi hj hk hl hn)
  rw [h.read hω side0 h0,h.read hω side1 h1,h.read hω side2 h2,
    h.read hω side3 h3,h.read hω side4 h4]
  exact LinearMap.congr_fun (cancel ω b) z

theorem five_of_canonical [FiniteDimensional ℂ V] (hr : 0 < r)
    (h : CanonicalForms A) (ss : SliceSemisimple τ σ) : FivePeriods τ σ := by
  obtain ⟨S,forms⟩ := h
  obtain ⟨M,hM⟩ := adapt τ σ S ss hr
  exact fun b => ⟨M,hM.reversible hr,hM.five forms b⟩

end CatLib.Frobenius.Hodge
