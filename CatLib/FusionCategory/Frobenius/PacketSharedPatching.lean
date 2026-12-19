/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:14:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketGrid
public import CatLib.FusionCategory.Frobenius.PacketTripleBound

/-! # Patching on the shared displacement space modulo global solutions -/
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


def SharedCollapse (l p q c : S) : Prop :=
  ∀ u ∈ sharedValues B l p q c, ∃ f : commutant B p q, f ≠ 0 ∧ f.val u ∈ allValues B p q

def HasShared : Prop :=
  ∀ l p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) → (∀ i : S, i ≤ l) →
    ∃ u ∈ sharedValues B l p q c, Separates B p q u

theorem shared_of_collapse (h : Collapses B p q) (l c : S) : SharedCollapse B l p q c :=
  fun u mem => h u mem.1.2

theorem shared_excludes {u : B} (sep : Separates B p q u)
    (mem : u ∈ sharedValues B l p q c) : ¬ SharedCollapse B l p q c := by
  intro collapse
  obtain ⟨f,ne,h⟩ := collapse u mem
  exact ne (sep f h)

variable [FiniteDimensional ℂ B]

theorem has_shared {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x) :
    HasShared B := by
  intro a i j k ij jk start finish
  obtain ⟨u,mem,y,eq⟩ := with_shared w ij jk start finish
  let R := packet (n := n) r i j
  let : R.Normal := packet_normal w.ok ij w.level
  have irr := w.irr
  have ss : (part B R).IsSemisimpleRepresentation := normal_restriction B.ρ R inferInstance
  exact ⟨u,mem,separate_projection w ij (canLift_of_semisimple (part B R) ss) eq⟩

theorem detect_patching (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) (h : SharedCollapse B l p q c) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  have w : WindowWitness B a v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  obtain ⟨u,mem,sep⟩ := has_shared B w l p q c pq qc first last
  exact shared_excludes B sep mem h

/-- A basis of the quotient suffices. The lifts need not be chosen compatibly
with any of the individual corrections or packet summands. -/
theorem shared_grid_iff {ι : Type} [Fintype ι]
    (e : Basis ι ℂ (sharedQuotient B l p q c))
    (v : ι → sharedValues B l p q c)
    (lift : ∀ i, (allValues B p q).mkQ (v i).val = (e i).val) :
    SharedCollapse B l p q c ↔
    ∀ t : ι → Fin (finrank ℂ (commutant B p q) + 1),
      ∃ f : commutant B p q, f ≠ 0 ∧
        f.val (∑ i, ((t i).val : ℂ) • (v i).val) ∈ allValues B p q := by
  constructor
  · intro h t
    exact h _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (v i).property)
  intro table u mem
  by_contra! fail
  let C := allValues B p q
  let Z := sharedValues B l p q c
  let a : sharedQuotient B l p q c := ⟨C.mkQ u,u,mem,rfl⟩
  let y := ∑ i, e.repr a i • v i
  have diff : u - y.val ∈ C := by
    have eq : C.mkQ y.val = C.mkQ u := by
      simp only [y,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,C,lift]
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (e.sum_repr a)
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sub,eq,sub_self]
  have good : Function.Injective (evalQuotient Z C (commutant B p q) (0+y)) := by
    rw [zero_add,evalQuotient_iff]
    intro f h
    by_contra ne
    apply fail f ne
    have b := push_global f diff
    rw [map_sub] at b
    simpa only [sub_add_cancel] using C.add_mem b h
  obtain ⟨t,ht⟩ := sample (evalQuotient Z C (commutant B p q)) v Finset.univ
    (fun i => e.repr a i) 0 good
  rw [zero_add,evalQuotient_iff] at ht
  obtain ⟨f,ne,hf⟩ := table t
  exact ne (ht f (by simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using hf))

omit [FiniteDimensional ℂ B] in
theorem shared_lifts {ι : Type} (e : Basis ι ℂ (sharedQuotient B l p q c)) :
    ∃ v : ι → sharedValues B l p q c, ∀ i, (allValues B p q).mkQ (v i).val = (e i).val := by
  choose v hv eq using fun i => (show ∃ u ∈ sharedValues B l p q c,
    (allValues B p q).mkQ u = (e i).val from (e i).property)
  exact ⟨fun i => ⟨v i,hv i⟩,eq⟩

end CatLib.Frobenius.External.Chord.PacketTest
