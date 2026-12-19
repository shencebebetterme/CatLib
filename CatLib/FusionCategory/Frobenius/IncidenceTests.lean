/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:20:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BranchFour
public import CatLib.FusionCategory.Frobenius.PacketSharedPatching
public import CatLib.FusionCategory.Frobenius.PacketCrossingTests
public import CatLib.FusionCategory.Frobenius.PacketMatchedTable

/-! # Restricting the geometric input to a single incidence -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory External Disk.Cuts Boundary PathGeometry Module
open External.Chord External.Chord.Defect
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace External.Chord.Defect
variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))

/-- A test using only the coefficient representation. -/
def StrictImages : Prop :=
  ∀ i m j : S, Gap i m → Gap m j → ambiguity B i j < possible B i j

theorem matrix_detection [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (h : ¬ StrictImages B) :
    JointOn (fun face : OrderedFace n S => (face.cut r).subtype) B := by
  unfold StrictImages at h
  push Not at h
  obtain ⟨i,m,j,im,mj,e⟩ := h
  have le : possible B i j ≤ ambiguity B i j := by
    by_contra bad
    exact e (lt_iff_le_not_ge.mpr ⟨ambiguity_le B i j,bad⟩)
  intro b hb
  have loc : Local B b := hb
  obtain ⟨v,hv⟩ := loc.primitive ok size i
  exact (hv.test ok size hr irr im mj loc).mp (le (hv.mem_possible ok size loc j))

end External.Chord.Defect

namespace External.Chord.PacketTest

variable {n r : ℕ} {S : Finset ℕ} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))

structure FanTests : Prop where
  common : CommonParameter B
  errors : ∀ p q : S, Gap p q → ∀ i ∈ active p q, ErrorTests B p q i
  different : DifferentFans B
  rank : SectorTests B
  single : UsableTests B
  direct : ∀ p q : S, Gap p q → ∀ c ∈ active p q, directSpace B c p q ≠ ⊥
  crossing : ∀ l p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) → (∀ i : S, i ≤ l) →
    CrossingTests B l p q c

theorem fan_tests [FiniteDimensional ℂ B] {b : groupCohomology.cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) : FanTests B :=
  ⟨common_parameter w.ok w.size w.level w.irr (missed w),
    fun _ _ pq _ hi => error_tests B w pq hi,different_fans w,sector_tests w,usable_tests w,fun _ _ g _ hc => direct_ne w g hc,
    fun _ _ _ _ => crossing_tests B w⟩

end External.Chord.PacketTest

namespace PathGeometry

/-- Geometry is needed only if the matrix inclusion is strict at every
short diagonal and the tests on neighboring twists, complementary sets of marks
and packet constituents hold, including the two incident twist averages.
One incidence can be chosen separately for each system. -/
def IncidenceTests : Prop :=
  ∀ (n r : ℕ), 6 ≤ n → 3 ≤ r →
    ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 6 ≤ S.card →
      ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
        B.ρ.IsIrreducible → 3*S.card + S.card%2 ≤ finrank ℂ B + 11 →
        Chord.quadraticRank S.card ≤ finrank ℂ B →
        MovesNeighbors B.ρ → SparseFans B.ρ → LargeNeighbors B.ρ → StrictImages B →
        EnoughFixed B → StrictSplits B → NeighborImages B → PacketTest.Necessary B →
        PacketTest.EnoughQuotients B → PacketTest.TriangleTests B → PacketTest.FanTests B →
        PacketTest.StrictValues B → PacketTest.EnoughTail B → PacketTest.HasFrames B →
        PacketTest.HasMatched B →
        ∃ i m j : S, Gap i m ∧ Gap m j ∧ TwoCharts B i j

/-- The common quantifiers for the two forms of packet patching. -/
def PatchingWith (test : ∀ {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
    S → S → S → S → Prop) : Prop :=
  ∀ (n r : ℕ), 6 ≤ n → 3 ≤ r →
    ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 6 ≤ S.card →
      ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
        B.ρ.IsIrreducible → 3*S.card + S.card%2 ≤ finrank ℂ B + 11 →
        Chord.quadraticRank S.card ≤ finrank ℂ B →
        MovesNeighbors B.ρ → SparseFans B.ρ → LargeNeighbors B.ρ → StrictImages B →
        EnoughFixed B → StrictSplits B → NeighborImages B → PacketTest.Necessary B →
        PacketTest.EnoughQuotients B → PacketTest.TriangleTests B → PacketTest.FanTests B →
        ∃ l p q c : S, Gap p q ∧ Gap q c ∧ (∀ i : S, p ≤ i) ∧ (∀ i : S, i ≤ l) ∧
          test B l p q c

/-- A purely linear sufficient condition for the ordered boundary step
above five marks, for systems passing the simple quotient tests.
For each displacement shared by the crossing and all the averaging tests,
one nonzero endomorphism of the
packet must send it into the space of globally attainable values. -/
def PacketPatching : Prop :=
  PatchingWith (fun {_ _ _} B _ => PacketTest.SharedCollapse B)

/-- Finite trace-one systems for each coefficient representation. -/
def FanTablePatching : Prop :=
  PatchingWith (fun {_ _ _} B _ => PacketTest.FanTable B)

/-- Only test displacements compatible with the incident twists at every mark. -/
def MatchedPatching : Prop :=
  PatchingWith (fun {_ _ _} B _ => PacketTest.MatchedTable B)

theorem FanTablePatching.matched (h : FanTablePatching) : MatchedPatching := by
  intro n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans
  obtain ⟨l,p,q,c,pq,qc,start,finish,table⟩ :=
    h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans
  exact ⟨l,p,q,c,pq,qc,start,finish,
    PacketTest.matched_of_fan B ok (by omega) irr pq qc start table⟩

theorem MatchedPatching.incidence (h : MatchedPatching) : IncidenceTests := by
  intro n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans _ _ _ matched
  obtain ⟨l,p,q,c,pq,qc,start,finish,table⟩ :=
    h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans
  obtain ⟨u,mem,sep⟩ := matched l p q c pq qc start finish
  obtain ⟨f,ne,hit⟩ := (PacketTest.matched_table_iff B ok (by omega) irr pq qc start).mp table u mem
  exact (ne (sep f hit)).elim

theorem fan_patching_iff : FanTablePatching ↔ PacketPatching := by
  constructor
  · intro h n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans
    obtain ⟨l,p,q,c,pq,qc,start,finish,t⟩ :=
      h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
        packets quotients triangles fans
    exact ⟨l,p,q,c,pq,qc,start,finish,
      (PacketTest.fan_table_iff B ok (by omega) irr pq qc start).mp t⟩
  · intro h n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans
    obtain ⟨l,p,q,c,pq,qc,start,finish,t⟩ :=
      h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
        packets quotients triangles fans
    exact ⟨l,p,q,c,pq,qc,start,finish,
      (PacketTest.fan_table_iff B ok (by omega) irr pq qc start).mpr t⟩

theorem PacketPatching.incidence (h : PacketPatching) : IncidenceTests := by
  intro n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans _ _ _ shared
  obtain ⟨l,p,q,c,pq,qc,start,finish,collapse⟩ :=
    h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans
  obtain ⟨u,mem,sep⟩ := shared l p q c pq qc start finish
  exact (PacketTest.shared_excludes B sep mem.1 collapse).elim

/-- A sufficient geometric construction with a four-mark source. -/
def TransverseCurves : Prop :=
  ∀ (n r : ℕ), 6 ≤ n → 3 ≤ r →
    ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 6 ≤ S.card →
      ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
        B.ρ.IsIrreducible → 3*S.card + S.card%2 ≤ finrank ℂ B + 11 →
        Chord.quadraticRank S.card ≤ finrank ℂ B →
        MovesNeighbors B.ρ → SparseFans B.ρ → LargeNeighbors B.ρ → StrictImages B →
        EnoughFixed B → StrictSplits B → NeighborImages B → PacketTest.Necessary B →
        PacketTest.EnoughQuotients B → PacketTest.TriangleTests B → PacketTest.FanTests B →
        PacketTest.StrictValues B → PacketTest.EnoughTail B → PacketTest.HasFrames B →
        PacketTest.HasShared B →
        ∃ i m j l : S, Gap i m ∧ Gap m j ∧ j < l ∧ BranchFour B i m j l

theorem TransverseCurves.incidence (h : TransverseCurves) : IncidenceTests := by
  intro n r hn hr S ok size B _ irr parity quad moves sparse large strict enough splits images
    packets quotients triangles fans values excess frames shared
  obtain ⟨i,m,j,l,im,mj,_,charts⟩ :=
    h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
      packets quotients triangles fans values excess frames (PacketTest.HasMatched.shared B shared)
  exact ⟨i,m,j,im,mj,charts.charts B ok (by omega)⟩

theorem IncidenceTests.boundary (h : IncidenceTests)
    (five : ∀ r, 3 ≤ r → PentagonTests r) : OrderedBoundary := by
  apply boundary_of_pentagons (fun r hr => pentagons_of_tests five r (by omega))
  intro n r hn hr S ok size B _ irr parity quad _ _ _ _ moves _ _ sparse large
  by_cases strict : StrictImages B
  · intro b hb
    by_contra bad
    have ne : invisible B ≠ ⊥ := by
      intro e
      have mem := (invisible_iff B b).mpr hb
      rw [e,Submodule.mem_bot] at mem
      exact bad mem
    have enough := enough_fixed B ok (by omega) (by omega) irr ne
    choose y hy using omitted B b ok (show 5 ≤ S.card by omega) hb
    have counter : WindowWitness B b y := ⟨by omega,ok,by omega,irr,hb,bad,hy⟩
    have splits := strict_splits counter
    have images := neighbor_images counter size
    have triangles := PacketTest.triangle_tests counter
    have fans := PacketTest.fan_tests B counter
    have packets := PacketTest.necessary counter
    have quotients := PacketTest.enough_quotients counter
    have values := PacketTest.strict_values B ok (by omega) (by omega) irr ne
    have frames := PacketTest.has_frames counter
    have shared := PacketTest.has_matched B counter
    have excess := PacketTest.EnoughFrames.tail B ok (PacketTest.HasFrames.enough B frames)
    obtain ⟨i,m,j,im,mj,c⟩ :=
      h n r hn hr S ok size B irr parity quad moves sparse large strict enough splits images
        packets quotients triangles fans values excess frames shared
    exact bad (c.joint B ok (by omega) (by omega) irr im mj b hb)
  exact matrix_detection B ok (by omega) (by omega) irr strict

end PathGeometry

namespace Palcoux
theorem theorem11_of_incidence (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (h : IncidenceTests) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C := by
  have inj := h.boundary five
  have pure := (pureBraids_iff_remaining_centers inj).mpr braid
  exact intrinsic_iff.mpr (divisibility_of_proposition41
    (proposition41_of_pentagons eg pure.modular (pentagons_of_tests five) inj) C)

theorem theorem11_of_packet_patching (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (h : PacketPatching) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C :=
  theorem11_of_incidence eg braid five h.incidence C

theorem theorem11_of_fan_tables (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (h : FanTablePatching) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C :=
  theorem11_of_packet_patching eg braid five (fan_patching_iff.mp h) C

theorem theorem11_of_matched_tables (eg : Sphere.ConfigurationIntegrality)
    (braid : RemainingCenterBraids) (five : ∀ r, 3 ≤ r → PentagonTests r)
    (h : MatchedPatching) (C : Type*) [Category* C] [FusionCategory ℂ C] : Intrinsic C :=
  theorem11_of_incidence eg braid five h.incidence C

end Palcoux
end CatLib.Frobenius
