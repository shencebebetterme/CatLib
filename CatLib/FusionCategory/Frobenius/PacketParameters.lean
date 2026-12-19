/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:28:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketIncident

/-! # A common parameter for all packet errors at the same omitted mark -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i

local notation "F" => incident (S := S) n r i

/-- An element of L transports a K-fixed point to a point fixed by a
conjugate subgroup. The difference is fixed on their intersection. -/
def translated (K L : Subgroup G) : Submodule ℂ B :=
  ⨅ d : L, (invariantsOn B (K ⊓ K.comap (MulAut.conj d.val⁻¹).toMonoidHom)).comap
    (B.ρ d.val - 1)

/-- One vector for every incident twist, every packet, and every ordered face. -/
def parameters (i : S) : Submodule ℂ B :=
  translated B (away n r i) (incident n r i) ⊓ translated B (incident n r i) (away n r i) ⊓
    (⨅ p : S, ⨅ q : S, (errorSpace B p q i).comap (B.ρ (packetStep n r p q i) - 1)) ⊓
    ⨅ f : OrderedFace n S, invariantsOn B (away n r i ⊓ f.cut r) ⊔
      invariantsOn B (incident n r i ⊓ f.cut r)

def adjustments (i : S) : Submodule ℂ B :=
  invariantsOn B (away n r i) ⊔ invariantsOn B (incident n r i)

variable {B} {b : cocycles₁ B} {x : S → B} {y z : B}

theorem fixed_difference {K L : Subgroup G} (a : K ≤ fixesNegative b z)
    (d : L ≤ fixesNegative b y) : z-y ∈ invariantsOn B (K ⊓ L) := by
  apply (invariantsOn_iff B).mpr
  intro g hg
  have t : B.ρ g z - z = b g := a hg.1
  have u : B.ρ g y - y = b g := d hg.2
  rw [map_sub,eq_add_of_sub_eq t,eq_add_of_sub_eq u,add_sub_add_left_eq_sub]

theorem translated_difference {K L : Subgroup G} (a : K ≤ fixesNegative b z)
    (d : L ≤ fixesNegative b y) : z-y ∈ translated B K L := by
  simp only [translated,Submodule.mem_iInf,Submodule.mem_comap]
  intro g
  have move {t : B} {h : G} (hfix : h ∈ fixesNegative b t) : transform b h t = t := by
    change B.ρ _ _ - b _ = _
    rw [← (show B.ρ h t - t = b h from hfix),sub_sub_cancel]
  rw [LinearMap.sub_apply,End.one_apply,← difference b,move (d g.property),sub_sub_sub_cancel_right]
  apply (invariantsOn_iff B).mpr
  intro h hh
  have m : g.val⁻¹ * h * g.val ∈ K := by
    simpa only [MulAut.conj_apply,inv_inv] using
      (show MulAut.conj g.val⁻¹ h ∈ K from hh.2)
  have e := move (a m)
  rw [map_mul,map_mul,map_inv,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply] at e
  rw [← difference b,move (a hh.1), (Equiv.symm_apply_eq _).mp e]

theorem away_primitive (w : WindowWitness B b x) (i : S) : away n r i ≤ fixesNegative b (x i) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,d,ai,di,rfl⟩
  exact w.omitMark i a d ai di

theorem error_formula (hy : F ≤ fixesNegative b y) :
    (B.ρ (D i) - 1) (x i - y) = omissionError B b x p q i := by
  have e : B.ρ (D i) y - y = b (D i) := hy (incident_motion _ _)
  change B.ρ (D i) (x i - y) - (x i - y) = B.ρ (D i) (x i) - b (D i) - x i
  rw [map_sub,← e]
  abel

theorem parameter_mem (w : WindowWitness B b x) (hy : F ≤ fixesNegative b y) :
    x i - y ∈ parameters B i := by
  have a := away_primitive w i
  simp only [parameters,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  refine ⟨⟨⟨translated_difference a hy,?_⟩,?_⟩,?_⟩
  · simpa only [neg_sub] using (translated B (F) (O)).neg_mem (translated_difference hy a)
  · intro p q
    rw [error_formula hy]
    exact omission_mem w
  intro f
  obtain ⟨t,ht⟩ := w.localize f
  have k : f.cut r ≤ fixesNegative b t := fun g hg => ht ⟨g,hg⟩
  exact Submodule.mem_sup.mpr ⟨_,fixed_difference a k,_,
    (invariantsOn B _).neg_mem (fixed_difference hy k),by abel⟩


end CatLib.Frobenius.External.Chord.PacketTest
