/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:28:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMeanSplit

/-! # The action of two crossing twists on the fixed space of the remaining marks -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect

def crossingGroup (n r : ℕ) (l p q c : S) :=
  Subgroup.closure ({bothEnds n r p c,bothEnds n r q l} : Set (orderedMoving (n := n) r 1 S))

local notation "Γ" => crossingGroup n r l p q c
local notation "H" => fixed B p q

/-- Unboundedness is independent of the coordinates chosen on the tail fixed space. -/
def UnboundedCrossing (l p q c : S) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
    ∀ L : ↥(fixed B p q) ≃ₗ[ℂ] E, ∃ v : fixed B p q, ∀ C : ℝ,
      ∃ (g : crossingGroup n r l p q c) (u : fixed B p q),
        B.ρ g.val v.val = u.val ∧ C < ‖L u‖

variable (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include ok pq qc first last

theorem crossing_stable (g : Γ) (v : H) : B.ρ g.val v.val ∈ H := by
  intro a d ap dp aq dq
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have incl : Γ ≤ Subgroup.centralizer {T a d} := by
    apply (Subgroup.closure_le _).mpr
    intro h hh
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
    rcases hh with rfl|h
    · exact (commute_of_separated ok (CyclicGap.sep (.inl pq) (.inl qc) aq dq)).eq
    have e : _ = T q l := h
    rw [e,both_swap n r q l]
    exact (commute_of_separated ok (CyclicGap.sep lp (.inl pq) ap dp)).eq
  have comm : Commute (T a d) g.val :=
    Subgroup.mem_centralizer_iff.mp (incl g.property) _ (Set.mem_singleton _)
  rw [← End.mul_apply,(comm.map B.ρ).eq,End.mul_apply,v.property a d ap dp aq dq]

variable [FiniteDimensional ℂ B]

theorem span_of_bounded_crossing (h : ¬ UnboundedCrossing B l p q c) :
    H ≤ imageSum B l p q c ⊔ jointFixed B l p q c := by
  let ρ (g : Γ) : End ℂ H :=
    ((B.ρ g.val).comp (H).subtype).codRestrict H (crossing_stable B ok pq qc first last g)
  have mul (a d : Γ) (v : H) : ρ (a*d) v = ρ a (ρ d v) := by
    apply Subtype.ext
    change B.ρ (a.val*d.val) v.val = B.ρ a.val (B.ρ d.val v.val)
    rw [map_mul,End.mul_apply]
  have unit (v : H) : ρ 1 v = v := Subtype.ext (by
    change B.ρ 1 v.val = v.val
    rw [map_one]; rfl)
  unfold UnboundedCrossing at h
  push Not at h
  obtain ⟨E,add,inner,finite,L,bdd⟩ := h
  have bound (v : H) : ∃ C : ℝ, ∀ g : Γ, ‖L (ρ g v)‖ ≤ C := by
    obtain ⟨C,hC⟩ := bdd v
    exact ⟨C,fun g => hC g (ρ g v) rfl⟩
  let P : Γ := ⟨T p c,Subgroup.subset_closure (Set.mem_insert _ _)⟩
  let Q : Γ := ⟨T q l,Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  intro u hu
  obtain ⟨a,v,pa,qa,e⟩ := TwoGenerators.split ρ mul unit L bound P Q ⟨u,hu⟩
  refine Submodule.mem_sup.mpr ⟨changeMap B p c v.val + changeMap B q l v.val,
    Submodule.mem_sup.mpr ⟨_,⟨v.val,v.property,rfl⟩,_,⟨v.val,v.property,rfl⟩,rfl⟩,
    a.val,⟨⟨a.property,sub_eq_zero.mpr (congrArg Subtype.val pa)⟩,
      sub_eq_zero.mpr (congrArg Subtype.val qa)⟩,?_⟩
  rw [add_comm,← add_assoc]
  exact (congrArg Subtype.val e).symm

end CatLib.Frobenius.External.Chord.PacketTest
