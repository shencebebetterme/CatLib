/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:03:28 +08:00
-/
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
implies global consistency. Solving first on a chosen set of marks
replaces d by the dimension of their joint fixed space and counts
only the marks outside the chosen set.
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

abbrev CutPair (S : Finset ℕ) := {a : ℕ × ℕ // a.1 ∈ S ∧ a.2 ∈ S ∧ a.1 < a.2}

def cutInterval (n r : ℕ) (S : Finset ℕ) (a : CutPair S) :
    orderedMoving (n := n) r 1 S :=
  ⟨reorder r 1 (projection r _ (between n a.val.1 a.val.2)),
    Subgroup.subset_closure ⟨_,a.property.1,_,a.property.2.1,a.property.2.2,rfl⟩⟩

theorem exists_face (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (E : Finset ℕ) (lt : E.card < S.card) :
    ∃ f : OrderedFace n S, ∀ a : CutPair S, a.val.1 ∈ E → a.val.2 ∈ E →
      cutInterval n r S a ∈ f.cut r := by
  obtain ⟨i,hi,j,hj,ij,x,y,h⟩ := common_branch size E lt
  refine ⟨⟨1,S,i,j,ok,rfl,hi,hj,ij,x,y⟩,?_⟩
  intro a p q
  obtain ⟨m,k,l⟩ := a.property
  change (cutInterval n r S a).val ∈ orderedMoving r 1 (inner S i j) ⊔ orderedMoving r 1 (outer S i j)
  rcases h with h|h
  · apply (le_sup_left : orderedMoving (n := n) r 1 (inner S i j) ≤ _)
    exact Subgroup.subset_closure ⟨_,Finset.mem_filter.mpr ⟨m,h _ m p⟩,
      _,Finset.mem_filter.mpr ⟨k,h _ k q⟩,l,rfl⟩
  · apply (le_sup_right : orderedMoving (n := n) r 1 (outer S i j) ≤ _)
    exact Subgroup.subset_closure ⟨_,Finset.mem_filter.mpr ⟨m,h _ m p⟩,
      _,Finset.mem_filter.mpr ⟨k,h _ k q⟩,l,rfl⟩

/-- Vectors fixed by every interval twist whose two ends are in T. -/
def fixedOnMarks (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) (T : Finset ℕ) :
    Submodule ℂ B where
  carrier := {x | ∀ a : CutPair S, a.val.1 ∈ T → a.val.2 ∈ T → B.ρ (cutInterval n r S a) x = x}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun {x y} hx hy a p q => by rw [map_add,hx a p q,hy a p q]
  smul_mem' := fun t x hx a p q => by rw [map_smul,hx a p q]

/-- First solve all primitive equations with ends in T. Only the joint
fixed space remains available for corrections. -/
theorem boundary_fixed_space (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (T : Finset ℕ) (lt : T.card + 2 * Module.finrank ℂ (fixedOnMarks B T) + 2 < S.card)
    (b : cocycles₁ B) (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype) :
    H1π B b = 0 := by
  let A (a : CutPair S) : Module.End ℂ B := B.ρ (cutInterval n r S a) - 1
  let K := fixedOnMarks B T
  have localSol (E : Finset ℕ) (h : E.card < S.card) :
      ∃ v : B, ∀ a : CutPair S, a.val.1 ∈ E → a.val.2 ∈ E → A a v = b (cutInterval n r S a) := by
    obtain ⟨f,hf⟩ := exists_face (r := r) ok size E h
    obtain ⟨v,hv⟩ := hb f
    exact ⟨v,fun a p q => hv ⟨_,hf a p q⟩⟩
  obtain ⟨v,hv⟩ := localSol T (by omega)
  obtain ⟨z,hz⟩ := solve_of_small_tests (fun a => (A a).comp K.subtype)
    (fun a => b (cutInterval n r S a) - A a v) (by
      intro u hu
      let L := u.image fun a => a.val.1
      let R := u.image fun a => a.val.2
      have card : (T ∪ (L ∪ R)).card < S.card := by
        have := Finset.card_union_le L R
        have hl : L.card ≤ u.card := Finset.card_image_le
        have hr : R.card ≤ u.card := Finset.card_image_le
        have ht := Finset.card_union_le T (L ∪ R)
        change T.card + 2 * Module.finrank ℂ K + 2 < S.card at lt
        omega
      obtain ⟨w,hw⟩ := localSol _ card
      have mem : w-v ∈ K := by
        intro a p q
        have eq : A a (w-v) = 0 := by
          rw [map_sub,hw a (Finset.mem_union_left _ p) (Finset.mem_union_left _ q),hv a p q,sub_self]
        exact sub_eq_zero.mp eq
      refine ⟨⟨_,mem⟩,fun a ha => ?_⟩
      change A a (w-v) = _
      have p : a.val.1 ∈ L := Finset.mem_image_of_mem _ ha
      have q : a.val.2 ∈ R := Finset.mem_image_of_mem _ ha
      rw [map_sub,hw a (Finset.mem_union_right _ (Finset.mem_union_left _ p))
        (Finset.mem_union_right _ (Finset.mem_union_right _ q))])
  let x := z.val + v
  have hx (a) : A a x = b (cutInterval n r S a) := by
    rw [show x = z.val + v from rfl,map_add,show A a z.val = _ from hz a,sub_add_cancel]
  let G := orderedMoving (n := n) r 1 S
  have le : G ≤ (fixesNegative b x).map G.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,j,hj,ij,rfl⟩
    let a : CutPair S := ⟨(i,j),hi,hj,ij⟩
    exact ⟨cutInterval n r S a,hx a,rfl⟩
  apply (H1π_eq_zero_iff b).mpr
  refine ⟨x,funext fun g => ?_⟩
  obtain ⟨y,hy,e⟩ := le g.property
  obtain rfl : y = g := Subtype.ext e
  exact hy

theorem boundary_small_rank (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (lt : 2 * Module.finrank ℂ B + 2 < S.card)
    (b : cocycles₁ B) (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype) :
    H1π B b = 0 := by
  apply boundary_fixed_space r ok size B ∅ _ b hb
  have := (fixedOnMarks B ∅).finrank_le
  rw [Finset.card_empty]
  omega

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

/-- Every set of marks must have sufficiently many joint fixed vectors
for a simple coefficient system to require a separate test. -/
def FixedSpaceTests (n r : ℕ) : Prop :=
  ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 n → 5 ≤ S.card →
    ∀ (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B],
      B.ρ.IsIrreducible →
      (∀ T ⊆ S, S.card ≤ T.card + 2 * Module.finrank ℂ (fixedOnMarks B T) + 2) →
        JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B

theorem orderedBoundaryAt_iff_fixed : OrderedBoundaryAt n r ↔ FixedSpaceTests n r := by
  refine ⟨fun h T ok size B _ irr _ => h.faces ok size _ B rfl inferInstance,?_⟩
  intro h
  apply orderedBoundaryAt_iff_simple.mpr
  intro T ok size B _ irr _
  by_cases bound : ∀ U ⊆ T, T.card ≤ U.card + 2 * Module.finrank ℂ (fixedOnMarks B U) + 2
  · exact h T ok size B irr bound
  push Not at bound
  obtain ⟨U,_,lt⟩ := bound
  exact boundary_fixed_space r ok size B U lt

theorem boundary_of_single_twist (r : ℕ) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]
    (a : CutPair S) (fixed : ∀ v : B, B.ρ (cutInterval n r S a) v = v → v = 0)
    (b : cocycles₁ B) (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype) :
    H1π B b = 0 := by
  let T := ({a.val.1,a.val.2} : Finset ℕ)
  have eq : fixedOnMarks B T = ⊥ := by
    apply bot_unique
    intro v hv
    exact (Submodule.mem_bot ℂ).mpr (fixed v (hv a (by simp [T]) (by simp [T])))
  refine boundary_fixed_space r ok size B T ?_ b hb
  have le : T.card ≤ 2 := by
    simpa only [Finset.card_singleton] using Finset.card_insert_le a.val.1 ({a.val.2} : Finset ℕ)
  rw [eq,finrank_bot]
  omega

end CatLib.Frobenius.External
