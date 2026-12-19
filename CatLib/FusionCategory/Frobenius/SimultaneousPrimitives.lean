/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:22:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DefectSpace

/-! # Simultaneous primitives for the full kernel of boundary restriction -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r


/-- Fix a linear choice of a cocycle for each invisible class. -/
structure Section where
  lift : invisible B →ₗ[ℂ] cocycles₁ B
  eq : ∀ x, H1π B (lift x) = x.val

theorem hasSection : Nonempty (Section B) := by
  obtain ⟨s,hs⟩ := (H1π B).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (H1π_onto B))
  exact ⟨⟨s.comp (invisible B).subtype,fun x => LinearMap.congr_fun hs x.val⟩⟩

variable {B} (s : Section B)

theorem Section.localClass (x : invisible B) : Local B (s.lift x) :=
  (invisible_iff _ _).mp (by rw [s.eq]; exact x.property)

def Section.solutions (R : Set S) : Submodule ℂ (B × invisible B) where
  carrier := {z | ∀ i j : S, i ∈ R → j ∈ R →
    B.ρ (T i j) z.1 - z.1 = s.lift z.2 (T i j)}
  zero_mem' := by
    intro i j _ _
    simp
    rfl
  add_mem' := by
    intro x y hx hy i j hi hj
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm,hx i j hi hj,hy i j hi hj]
    rfl
  smul_mem' := by
    intro t x hx i j hi hj
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,← smul_sub,hx i j hi hj]
    rfl

variable (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
include ok size

theorem Section.project (i : S) :
    Function.Surjective ((LinearMap.snd ℂ B (invisible B)).comp
      (s.solutions {j | j ≠ i}).subtype) := by
  intro x
  obtain ⟨v,hv⟩ := (s.localClass x).primitive ok size i
  exact ⟨⟨(v,x),hv⟩,rfl⟩

variable [FiniteDimensional ℂ B] (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (nonzero : invisible B ≠ ⊥)
include hr irr nonzero

theorem Section.disjoint {R U : Set S} (cover : ∀ i, i ∈ R ∨ i ∈ U)
    {p q : S} (gap : Gap p q) (hp : p ∈ R ∩ U) (hq : q ∈ R ∩ U) :
    s.solutions R ⊓ s.solutions U = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨v,x⟩ h
  have each (i j : S) (hj : j ∈ R ∩ U) : T i j ∈ fixesNegative (s.lift x) v :=
    (cover i).elim (fun a => h.1 i j a hj.1) (fun a => h.2 i j a hj.2)
  have step (i) : packetStep n r p q i ∈ fixesNegative (s.lift x) v :=
    (fixesNegative _ v).mul_mem (each i p hp) ((fixesNegative _ v).inv_mem (each i q hq))
  have e : x = 0 := Subtype.ext (by
    rw [← s.eq x]
    exact packet_detect B _ ok size (s.localClass x) hr irr gap v step)
  subst x
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  let y : invisible B := ⟨a,ha⟩
  have bad : H1π B (s.lift y) ≠ 0 := by rw [s.eq]; exact ne
  have fix (i) : packetStep n r p q i ∈ stabilizes (homogeneous (s.lift y)) (v,0) := by
    let t := packetStep n r p q i
    have z : B.ρ t v - v = s.lift 0 t := step i
    rw [map_zero] at z
    change (B.ρ t v - (0:ℂ) • s.lift y t,(0:ℂ)) = (v,0)
    rw [zero_smul,sub_zero,sub_eq_zero.mp (show B.ρ t v - v = 0 from z)]
  have ev := packet_fixed B hr ok size irr (s.lift y) (s.localClass y) bad gap (v,0) rfl fix
  have eq : v = 0 := congrArg (Prod.fst : B × ℂ → B) ev
  exact Prod.ext eq rfl

end CatLib.Frobenius.External.Chord.Defect
