/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:47:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTests
public import CatLib.FusionCategory.Frobenius.OmissionBound

/-! # One simultaneous system for a whole invisible cohomology space -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q

open Defect

/-- Right hand sides shared by all equations indexed by A. -/
def testValues {W : Type} [AddCommGroup W] [Module ℂ W]
    (M : S → End ℂ W) (A : Finset S) : Submodule ℂ W where
  carrier := {u | ∃ y : W, ∀ i ∈ A, M i y - y = u}
  zero_mem' := ⟨0,fun i _ => by rw [map_zero,sub_self]⟩
  add_mem' := by
    rintro _ _ ⟨y,hy⟩ ⟨z,hz⟩
    exact ⟨y+z,fun i hi => by rw [map_add,add_sub_add_comm,hy i hi,hz i hi]⟩
  smul_mem' := by
    rintro a _ ⟨y,hy⟩
    exact ⟨a • y,fun i hi => by rw [map_smul,← smul_sub,hy i hi]⟩

def constantValues (p q : S) (A : Finset S) :=
  testValues (fun i => B.ρ (packetStep n r p q i)) A

def allValues (p q : S) := constantValues B p q (active p q)

def localValues (p q : S) : Submodule ℂ B :=
  ⨅ j : S, ⨅ (_ : j ∈ active p q), constantValues B p q ((active p q).erase j)

theorem values_le : allValues B p q ≤ localValues B p q := by
  refine le_iInf fun j => le_iInf fun _ => ?_
  rintro _ ⟨v,h⟩
  exact ⟨v,fun i hi => h i (Finset.mem_of_mem_erase hi)⟩

variable {B} (s : Defect.Section B)

def compatible (p q : S) : Submodule ℂ (B × invisible B) where
  carrier := {t | ∃ v : B, ∀ i ∈ active p q,
    B.ρ (packetStep n r p q i) v - v = t.1 + s.lift t.2 (packetStep n r p q i)}
  zero_mem' := by
    refine ⟨0,fun i _ => ?_⟩
    simp
    rfl
  add_mem' := by
    rintro a b ⟨v,h⟩ ⟨y,k⟩
    refine ⟨v+y,fun i hi => ?_⟩
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm,h i hi,k i hi]
    rw [add_add_add_comm]
    rfl
  smul_mem' := by
    rintro a t ⟨v,h⟩
    refine ⟨a • v,fun i hi => ?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,← smul_sub,h i hi,smul_add]
    rfl

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)

include ok size

omit [FiniteDimensional ℂ B] in
theorem into_local (t : compatible s p q) : t.val.1 ∈ localValues B p q := by
  obtain ⟨v,h⟩ := t.property
  simp only [localValues,Submodule.mem_iInf]
  intro j hj
  simp only [active,Finset.mem_erase] at hj
  obtain ⟨x,hx⟩ := (s.localClass t.val.2).primitive ok size j
  refine ⟨v-x,fun i hi => ?_⟩
  obtain ⟨ij,hi⟩ := Finset.mem_erase.mp hi
  have a : B.ρ (D i) x - x = s.lift t.val.2 (D i) :=
    (fixesNegative _ x).mul_mem (hx i p ij hj.2.1.symm)
      ((fixesNegative _ x).inv_mem (hx i q ij hj.1.symm))
  rw [map_sub,sub_sub_sub_comm,h i hi,a,add_sub_cancel_right]

include hr irr pq

omit pq [FiniteDimensional ℂ B] in
theorem witness {u : invisible B} (ne : u ≠ 0) :
    ∃ x : S → B, WindowWitness B (s.lift u) x := by
  have loc := s.localClass u
  choose v hv using omitted B (s.lift u) ok size loc
  exact ⟨v,hr,ok,size,irr,loc,fun h => ne (Subtype.ext ((s.eq u).symm.trans h)),hv⟩

theorem fst_inj :
    Function.Injective ((LinearMap.fst ℂ B (invisible B)).comp (compatible s p q).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨⟨z,u⟩,⟨v,h⟩⟩ e
  change z = 0 at e
  subst z
  suffices u = 0 by subst u; rfl
  by_contra ne
  obtain ⟨x,w⟩ := witness s ok size hr irr ne
  apply w.fail
  apply packet_detect B _ ok size w.localize hr irr pq v
  intro i
  by_cases off : i = p ∨ i = q
  · have g := inactive w pq i off v
    change B.ρ (D i) v - s.lift u (D i) = v at g
    change B.ρ (D i) v - v = s.lift u (D i)
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp g).trans (add_comm _ _))
  have a := h i (by simp [active,(not_or.mp off).1,(not_or.mp off).2])
  exact a.trans (zero_add _)

include qc first in
omit [FiniteDimensional ℂ B] in
theorem snd_onto :
    Function.Surjective ((LinearMap.snd ℂ B (invisible B)).comp (compatible s p q).subtype) := by
  intro u
  by_cases e : u = 0
  · exact ⟨0,(map_zero _).trans e.symm⟩
  obtain ⟨x,w⟩ := witness s ok size hr irr e
  obtain ⟨y,z,h⟩ := common_motion w pq qc first
  refine ⟨⟨(z-y,u),y,fun i hi => ?_⟩,rfl⟩
  simp only [active,Finset.mem_erase] at hi
  have a : B.ρ (D i) y - s.lift u (D i) = z := h i hi.2.1 hi.1
  change B.ρ (D i) y - y = z-y + s.lift u (D i)
  rw [← a]
  abel

end CatLib.Frobenius.External.Chord.PacketTest
