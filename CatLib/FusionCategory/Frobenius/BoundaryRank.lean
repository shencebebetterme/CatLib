module

public import CatLib.FusionCategory.Frobenius.CommonBranch
public import CatLib.FusionCategory.Frobenius.OrderedBoundary
public import CatLib.FusionCategory.Frobenius.SimpleRestriction

/-! # Boundary detection in small coefficient rank

Use the moving group itself and the intersections with all reorders
of proper cuts. These tests are equivalent to the existential cover
formulation. In rank d any d+1 interval generators use at most 2d+2
marks. When one more mark is available a proper branch contains all
these generators, so consistency of the primitive equations on cuts
implies global consistency.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

structure OrderedFace (n : ℕ) (S : Finset ℕ) where
  braid : GroupOn n
  marks : Finset ℕ
  i : ℕ
  j : ℕ
  valid : marks ⊆ Finset.Icc 1 n
  size : marks.card = S.card
  proper : Proper marks i j

variable {n r : ℕ} {S : Finset ℕ}
local notation "P" => orderedMoving (n := n) r 1 S

def OrderedFace.branch (r : ℕ) (f : OrderedFace n S) : Subgroup (Ordered r n) :=
  orderedMoving r f.braid (inner f.marks f.i f.j) ⊔
    orderedMoving r f.braid (outer f.marks f.i f.j)

def OrderedFace.cut (r : ℕ) (f : OrderedFace n S) : Subgroup (orderedMoving (n := n) r 1 S) :=
  (f.branch r).comap (orderedMoving (n := n) r 1 S).subtype

def FaceDetection (n r : ℕ) (S : Finset ℕ) (d : ℕ) : Prop :=
  ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
    Module.finrank ℂ B = d → B.ρ.IsSemisimpleRepresentation → ∀ b : cocycles₁ B,
      (∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype) → H1π B b = 0

theorem OrderedBoundaryAt.faces (h : OrderedBoundaryAt n r)
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (d : ℕ) : FaceDetection n r S d := by
  obtain ⟨G,grp,q,J,H,inst,D,eq,inj,cover⟩ := h S ok size
  let u : G →* P := q.codRestrict _ (fun x => eq.le ⟨x,rfl⟩)
  have onto : Function.Surjective u := by
    intro g
    obtain ⟨x,hx⟩ := eq.ge g.property
    exact ⟨x,Subtype.ext hx⟩
  intro B _ _ ss b hb
  let : FiniteDimensional ℂ (pull B u) := inferInstanceAs (FiniteDimensional ℂ B)
  have sem : (pull B u).ρ.IsSemisimpleRepresentation := by
    apply factor_semisimple ss u
    intro x
    obtain ⟨g,rfl⟩ := onto x
    exact ⟨g,1,(mul_one _).symm,fun _ => Commute.one_left _⟩
  have van : H1π (pull B u) (restrict b u) = 0 := by
    refine inj _ sem _ fun j => (trivialAlong_iff _ _).mp ?_
    obtain ⟨a,T,i,k,ht,sz,pr,le⟩ := cover j
    let f : OrderedFace n S := ⟨a,T,i,k,ht,sz,pr⟩
    obtain ⟨x,hx⟩ := hb f
    exact ⟨x,fun y => hx ⟨u (D j y),le ⟨y,rfl⟩⟩⟩
  obtain ⟨x,hx⟩ := (trivialAlong_iff b u).mpr van
  refine (H1π_eq_zero_iff b).mpr ⟨x,funext fun y => ?_⟩
  obtain ⟨z,rfl⟩ := onto y
  exact hx z

theorem orderedBoundaryAt_iff_faces : OrderedBoundaryAt n r ↔
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → 5 ≤ S.card → ∀ d, FaceDetection n r S d := by
  refine ⟨fun h _ ok size => h.faces ok size,?_⟩
  intro h T ok size
  let G := orderedMoving (n := n) r 1 T
  refine ⟨G,inferInstance,G.subtype,OrderedFace n T,fun f => f.cut r,fun _ => inferInstance,
    fun f => (f.cut r).subtype,Subgroup.range_subtype _,?_,?_⟩
  · intro B _ ss b hb
    exact h T ok size _ B rfl ss b fun f => (trivialAlong_iff _ _).mpr (hb f)
  intro f
  exact ⟨f.braid,f.marks,f.i,f.j,f.valid,f.size,f.proper,by
    rintro _ ⟨x,rfl⟩
    exact x.property⟩

private abbrev Pair (S : Finset ℕ) := {a : ℕ × ℕ // a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 < a.2}

private def interval (n r : ℕ) (S : Finset ℕ) (a : Pair S) :
    orderedMoving (n := n) r 1 S :=
  ⟨reorder r 1 (projection r _ (between n a.val.1 a.val.2)),
    Subgroup.subset_closure ⟨_,a.property.1,_,a.property.2.1,a.property.2.2,rfl⟩⟩

private theorem exists_face (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (u : Finset (Pair S)) (lt : 2 * u.card < S.card) :
    ∃ f : OrderedFace n S, ∀ a ∈ u, interval n r S a ∈ f.cut r := by
  let A := u.image fun a => a.val.1
  let B := u.image fun a => a.val.2
  have card : (A ∪ B).card < S.card := by
    have := Finset.card_union_le A B
    have ha : A.card ≤ u.card := Finset.card_image_le
    have hb : B.card ≤ u.card := Finset.card_image_le
    omega
  obtain ⟨i,hi,j,hj,ij,x,y,h⟩ := common_branch size (A ∪ B) card
  refine ⟨⟨1,S,i,j,ok,rfl,hi,hj,ij,x,y⟩,?_⟩
  intro a ha
  obtain ⟨m,k,l⟩ := a.property
  have p : a.val.1 ∈ A ∪ B := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have q : a.val.2 ∈ A ∪ B := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  change (interval n r S a).val ∈ orderedMoving r 1 (inner S i j) ⊔ orderedMoving r 1 (outer S i j)
  rcases h with h|h
  · apply (le_sup_left : orderedMoving (n := n) r 1 (inner S i j) ≤ _)
    exact Subgroup.subset_closure ⟨_,Finset.mem_filter.mpr ⟨m,h _ m p⟩,
      _,Finset.mem_filter.mpr ⟨k,h _ k q⟩,l,rfl⟩
  · apply (le_sup_right : orderedMoving (n := n) r 1 (outer S i j) ≤ _)
    exact Subgroup.subset_closure ⟨_,Finset.mem_filter.mpr ⟨m,h _ m p⟩,
      _,Finset.mem_filter.mpr ⟨k,h _ k q⟩,l,rfl⟩

theorem boundary_small_rank (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (lt : 2 * Module.finrank ℂ B + 2 < S.card)
    (b : cocycles₁ B) (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype) :
    H1π B b = 0 := by
  let A (a : Pair S) : Module.End ℂ B := B.ρ (interval n r S a) - 1
  obtain ⟨x,hx⟩ := solve_of_small_tests A (fun a => b (interval n r S a)) (by
    intro u hu
    obtain ⟨f,hf⟩ := exists_face (r := r) ok size u (by omega)
    obtain ⟨v,hv⟩ := hb f
    exact ⟨v,fun a ha => hv ⟨_,hf a ha⟩⟩)
  let G := orderedMoving (n := n) r 1 S
  have le : G ≤ (fixesNegative b x).map G.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,j,hj,ij,rfl⟩
    let a : Pair S := ⟨(i,j),hi,hj,ij⟩
    exact ⟨interval n r S a,hx a,rfl⟩
  apply (H1π_eq_zero_iff b).mpr
  refine ⟨x,funext fun g => ?_⟩
  obtain ⟨y,hy,e⟩ := le g.property
  obtain rfl : y = g := Subtype.ext e
  exact hy

theorem orderedBoundaryAt_iff_large : OrderedBoundaryAt n r ↔
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → 5 ≤ S.card →
      ∀ d, S.card ≤ 2*d + 2 → FaceDetection n r S d := by
  rw [orderedBoundaryAt_iff_faces]
  refine ⟨fun h S ok size d _ => h S ok size d,?_⟩
  intro h T ok size d B fd eq ss b hb
  rcases le_or_gt T.card (2*d + 2) with le|lt
  · exact h T ok size d le B eq ss b hb
  exact boundary_small_rank r ok size B (by omega) b hb

/-- Only large irreducible coefficients need to be tested on the
intersections of the moving group with the reordered split subgroups. -/
def LargeSimpleFaces (n r : ℕ) : Prop :=
  ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 5 ≤ S.card →
    ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
      B.ρ.IsIrreducible → S.card ≤ 2 * Module.finrank ℂ B + 2 →
        JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B

theorem orderedBoundaryAt_iff_simple : OrderedBoundaryAt n r ↔ LargeSimpleFaces n r := by
  refine ⟨fun h T ok size B _ irr _ => h.faces ok size _ B rfl inferInstance,?_⟩
  intro h
  apply orderedBoundaryAt_iff_faces.mpr
  intro T ok size d B _ _ ss
  apply joint_of_irreducible (fun f : OrderedFace n T => (f.cut r).subtype) _ B ss
  intro C _ irr
  rcases le_or_gt T.card (2 * Module.finrank ℂ C + 2) with le|lt
  · exact h T ok size C irr le
  · exact boundary_small_rank r ok size C lt

end CatLib.Frobenius.External
