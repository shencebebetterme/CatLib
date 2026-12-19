/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:58:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSectorTests
public import CatLib.FusionCategory.Frobenius.PacketLift

/-! # Testing one nonzero projection at a time -/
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
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable {B} {M : S → End ℂ W} {c : S}
local notation "L" => intertwining B p q M

def usable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
    (c p q : S) (M : S → End ℂ W) (f : intertwining B p q M) :=
  (sectors B c p q).map ((adjustable c p q M).mkQ.comp (f.val.prodMap f.val))

def UsableTests (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) : Prop :=
  ∀ p q : S, Gap p q → ∀ c ∈ active p q,
    ∀ U : Subrepresentation (part B (packet (n := n) r p q)), IsAtom U →
      ∀ f : intertwining B p q (matrices B p q U), f ≠ 0 →
        usable B c p q (matrices B p q U) f ≠ ⊥

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (hc : c ∈ active p q)
include ok size hr irr pq hc

theorem single_bound [FiniteDimensional ℂ W] (lift : CanLift B p q M) (f : L) (ne : f ≠ 0) :
    finrank ℂ (invisible B) ≤ finrank ℂ (usable B c p q M f) := by
  let J := LinearMap.toSpanSingleton ℂ (↥L) f
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a h
    exact (smul_eq_zero.mp (show a • f = 0 from h)).resolve_right ne
  refine le_trans (b := finrank ℂ (invisible B) * finrank ℂ ℂ) (by simp) ?_
  apply sector_rank ok size hr irr pq hc lift J inj
  intro a v hv
  refine ⟨a • v,Submodule.smul_mem _ a hv,?_⟩
  apply congrArg (adjustable c p q M).mkQ
  change f.val.prodMap f.val (a • v) = _
  rw [map_smul]
  rfl

omit ok size hr irr pq hc in
theorem usable_tests {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x) :
    UsableTests B := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro i j ij k hk V simple f ne
  exact Submodule.one_le_finrank_iff.mp (pos.trans_le
    (single_bound w.ok w.size w.level w.irr ij hk (canLift_of_onto (onto_simple V simple)) f ne))

theorem detect_single [FiniteDimensional ℂ W] (lift : CanLift B p q M) (f : L) (ne : f ≠ 0)
    (test : ∀ v ∈ sectors B c p q, f.val.prodMap f.val v ∈ adjustable c p q M) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  have zero : usable B c p q M f = ⊥ := by
    apply bot_unique
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact test v hv
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have h := single_bound ok size hr irr pq hc lift f ne
  rw [zero,finrank_bot] at h
  exact pos.not_ge h

/-- For the original matrices, no projection or constituent decomposition
is needed. The quotient removes every correctable pair of discrepancies. -/
def directSpace (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) (c p q : S) :=
  (sectors B c p q).map (adjustable c p q (fun i => B.ρ (packetStep n r p q i))).mkQ

theorem direct_bound :
    finrank ℂ (invisible B) ≤ finrank ℂ (directSpace B c p q) := by
  by_cases e : invisible B = ⊥
  · rw [e,finrank_bot]
    exact Nat.zero_le _
  let M (i : S) := B.ρ (D i)
  let f : intertwining B p q M := ⟨LinearMap.id,fun _ _ => rfl⟩
  have ne : f ≠ 0 := by
    intro eq
    have zero (v : B) : v = 0 := LinearMap.congr_fun (congrArg Subtype.val eq) v
    obtain ⟨a,ha,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
    obtain ⟨t⟩ := hasSection B
    let u : invisible B := ⟨a,ha⟩
    apply nz
    rw [← show H1π B (t.lift u) = a from t.eq u]
    apply packet_detect B _ ok size (t.localClass u) hr irr pq 0
    intro i
    change B.ρ _ 0 - 0 = _
    rw [map_zero,sub_self]
    exact (zero _).symm
  let : (N).Normal := packet_normal ok pq hr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  have h := single_bound ok size hr irr pq hc (canLift_of_semisimple (part B N) ss) f ne
  exact h

omit ok size hr irr pq hc in
theorem direct_ne {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
    (gap : Gap p q) (active_c : c ∈ active p q) : directSpace B c p q ≠ ⊥ := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  exact Submodule.one_le_finrank_iff.mp (pos.trans_le
    (direct_bound w.ok w.size w.level w.irr gap active_c))

theorem detect_adjustable
    (test : sectors B c p q ≤ adjustable c p q (fun i => B.ρ (D i))) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose x hx using omitted B b ok size loc
  have w : WindowWitness B b x := ⟨hr,ok,size,irr,loc,fail,hx⟩
  apply direct_ne w pq hc
  apply bot_unique
  rintro _ ⟨v,hv,rfl⟩
  rw [Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact test hv

end CatLib.Frobenius.External.Chord.PacketTest
