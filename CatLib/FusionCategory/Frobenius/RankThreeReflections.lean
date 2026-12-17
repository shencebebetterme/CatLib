/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:28:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourReflections
public import CatLib.FusionCategory.Frobenius.HexagonTriangle
public import CatLib.FusionCategory.Frobenius.TransverseTriangle

/-! # Rank-three integrality for scalar plus rank-one interval twists

The only possible obstruction is a triple of pairwise crossing intervals.
The five-endpoint identities give three commuting auxiliary twists, of
which at most one can be scalar. The linear algebra of a nonintegral
triangle forces at least two of them to be scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid Sphere ColoredBraid RankOneUpdate
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)
local notation "M" => End ℂ V
local notation "T" => (ρ '' intervalGenerators w)
local notation "U" => (ρ.toHomUnits '' intervalGenerators w)

namespace Hexagon

private def Lift (a : Mˣ) (A : M) : Prop := ∃ c : ℂ, a.val = A + c • 1

private theorem Lift.comm {a b : Mˣ} {A B : M} (ha : Lift a A) (hb : Lift b B)
    (h : Commute a b) : Commute A B := by
  obtain ⟨c,e⟩ := ha
  obtain ⟨d,f⟩ := hb
  have t : Commute a.val b.val := congrArg Units.val h.eq
  rw [e,f] at t
  exact commute_deviations t

private theorem Lift.central {a : Mˣ} {A : M} (ha : Lift a A) (h : A = 0) : Central a := by
  obtain ⟨c,e⟩ := ha
  rw [h,zero_add] at e
  intro x
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,e]
  exact ((Commute.one_left _).smul_left _).eq

private theorem unit_of_deviation {A : M} (h : A ∈ deviations T) :
    ∃ a ∈ U, Lift a A := by
  obtain ⟨_,_,⟨g,hg,rfl⟩,c,_,e⟩ := h
  exact ⟨_,⟨g,hg,rfl⟩,c,e⟩

private theorem deviation_of_unit (rank : IntervalReflections ρ) {a : Mˣ} (h : a ∈ U) :
    ∃ A : M, RankOneOrZero A ∧ Lift a A := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨c,m,u,φ,_,_,e⟩ := rank g hg
  exact ⟨_,⟨u,φ,rfl⟩,c,e.trans (add_comm _ _)⟩

theorem excludes [FiniteDimensional ℂ V] (rank : IntervalReflections ρ)
    {A B C : M} (h : BadCycle (deviations T) A B C) : False := by
  obtain ⟨a,ha,la⟩ := unit_of_deviation ρ h.a
  obtain ⟨b,hb,lb⟩ := unit_of_deviation ρ h.b
  obtain ⟨c,hc,lc⟩ := unit_of_deviation ρ h.c
  obtain ⟨x,hx,y,hy,z,hz,xb,xc,yc,ya,za,zb,xy,yz,zx,p,q,r⟩ :=
    auxiliary ρ.toHomUnits ha hb hc (fun t => h.noncommute (la.comm lb t))
      (fun t => h.rot.noncommute (lb.comm lc t))
      (fun t => h.rot.rot.noncommute (lc.comm la t))
  obtain ⟨X,rx,lx⟩ := deviation_of_unit ρ rank hx
  obtain ⟨Y,ry,ly⟩ := deviation_of_unit ρ rank hy
  obtain ⟨Z,rz,lz⟩ := deviation_of_unit ρ rank hz
  have a1 := h.transverse ry rx (ly.comm la ya) (ly.comm lc yc) (lx.comm lb xb)
    (lx.comm lc xc) (ly.comm lx xy.symm)
  have a2 := h.rot.transverse rz ry (lz.comm lb zb) (lz.comm la za) (ly.comm lc yc)
    (ly.comm la ya) (lz.comm ly yz.symm)
  have a3 := h.rot.rot.transverse rx rz (lx.comm lc xc) (lx.comm lb xb) (lz.comm la za)
    (lz.comm lb zb) (lx.comm lz zx.symm)
  have u := lx.central
  have v := ly.central
  have t := lz.central
  tauto

end Hexagon

variable [FiniteDimensional ℂ V]

theorem reflection_traces (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rank : IntervalReflections ρ) (dim : finrank ℂ V ≤ 3) (m : ℕ) : Tests T m := by
  have r : ∀ X ∈ T, ScalarPlusRankOne X := by
    rintro _ ⟨g,hg,rfl⟩
    exact rank g hg
  apply shifted_traces r _ m
  have two := (from_deviations T).tests (interval_two ρ q)
  intro l hl len
  by_cases small : l.length ≤ 2
  · exact two l hl small
  obtain ⟨A,B,C,rfl⟩ : ∃ A B C, l = [A,B,C] := by
    rcases l with _|⟨X,_|⟨Y,_|⟨Z,_|⟨W,l⟩⟩⟩⟩ <;> simp_all
    omega
  rw [List.prod_cons,List.prod_cons,List.prod_singleton]
  by_contra bad
  exact Hexagon.excludes ρ rank (A := A) (B := B) (C := C)
    ⟨dim,deviations_rank,two,hl _ (by simp),hl _ (by simp),hl _ (by simp),bad⟩

/-- Every strand count and coloring. Rigidity and finite determinant
are unnecessary for these low-rank interval reflections. -/
theorem integralModel_rank_three_reflections (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rank : IntervalReflections ρ) (dim : finrank ℂ V ≤ 3) : IntegralModel ρ := by
  apply (integralModel_iff_interval_traces ρ irr q).mpr
  intro l _ _ gen
  rw [map_list_prod]
  apply reflection_traces ρ q rank dim _ _ _ le_rfl
  intro X hX
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hX
  exact ⟨g,gen g hg,rfl⟩

end CatLib.Frobenius.External
