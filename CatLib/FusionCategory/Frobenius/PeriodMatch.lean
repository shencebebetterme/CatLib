/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:36:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveFinite
import Mathlib.Tactic.Group

/-! # One evaluation per matching four-disk partition -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid groupCohomology Boundary Sphere
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type} [Fintype I] {J : Type*} [Fintype J] (τ : I ≃ J)
    {n r : ℕ} {w : Fin n → J} {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Colored r w) V)
    (N : Normalizations τ σ) (b : cocycles₁ (Rep.of σ.dual))

local notation "A" => Rep.of σ.dual
local notation "G" => Colored r w


variable (X Y : Colored r w)

def Matches (p : Partition (content w ∘ τ)) (g : G) : Prop :=
  g * X = p.loop τ (Four.zero r) * g ∧ g * Y = p.loop τ (Four.one r) * g

abbrev MatchesAt := {p : Partition (content w ∘ τ) // ∃ g, Matches τ X Y p g}

def readAt (p : Partition (content w ∘ τ)) (g : G) : Module.Dual ℂ V :=
  ((N p.first p.second p.third p.last p.active).period
    (restrict b (standard τ r p.first p.second p.third p.last p.active))).comp (σ g)

def entry (p : MatchesAt τ X Y) := readAt τ σ N b p.val p.property.choose

omit [Fintype J] in
private theorem central_match {g h Z U : Colored r w}
    (a : g * Z = U * g) (c : h * Z = U * h) : Commute (g * h⁻¹) U := by
  have e : h⁻¹ * U = Z * h⁻¹ := by
    rw [eq_comm,mul_inv_eq_iff_eq_mul,mul_assoc,← c,inv_mul_cancel_left]
  show g * h⁻¹ * U = U * (g * h⁻¹)
  rw [mul_assoc,e,← mul_assoc,a,mul_assoc]

theorem readAt_unique (hr : 0 < r) (p : Partition (content w ∘ τ)) (g h : G)
    (hg : Matches τ X Y p g) (hh : Matches τ X Y p h) :
    readAt τ σ N b p g = readAt τ σ N b p h := by
  have hc := Four.commute_all (p.loop τ) (central_match hg.1 hh.1) (central_match hg.2 hh.2)
  have eq := Four.Normalization.centralizer (p.loop τ) (N _ _ _ _ p.active) hr b (g*h⁻¹) hc
  let t : Module.Dual ℂ V := (N _ _ _ _ p.active).period (restrict b (p.loop τ))
  apply LinearMap.ext
  intro z
  have e := LinearMap.congr_fun eq (σ g z)
  change t (σ (g*h⁻¹)⁻¹ (σ g z)) = t (σ g z) at e
  rw [mul_inv_rev,inv_inv,map_mul,Module.End.mul_apply,Representation.inv_self_apply] at e
  exact e.symm

theorem reads_iff_entry (hr : 0 < r) (z : V) (t : ℂ) :
    Reads τ σ N b z X Y t ↔ ∃ p, t = entry τ σ N b X Y p z := by
  constructor
  · rintro ⟨p,g,hx,hy,ht⟩
    let q : MatchesAt τ X Y := ⟨p,g,hx,hy⟩
    refine ⟨q,?_⟩
    unfold entry
    rw [← readAt_unique τ σ N b X Y hr p g q.property.choose ⟨hx,hy⟩ q.property.choose_spec]
    exact ht
  · rintro ⟨p,rfl⟩
    exact ⟨p.val,p.property.choose,p.property.choose_spec.1,p.property.choose_spec.2,rfl⟩

end CatLib.Frobenius.Disk
