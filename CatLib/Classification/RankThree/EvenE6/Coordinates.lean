/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:53:03 +08:00
-/
module

public import CatLib.Models.EvenE6.Channels
public import CatLib.FusionCategory.FusionMultiplicity.ForwardSymbols

/-! # Nontrivial associator coordinates for the even E₆ rules

We use the order of intermediate channels of Hagge and Hong, *Some
non-braided fusion categories of rank 3*, §4 (arXiv:0704.0208), as in
`CatLib.Models.EvenE6`. In CatLib a row is a left path. The matrices
here are therefore transposes of the corresponding printed tables.
-/

@[expose] public section
noncomputable section
namespace CatLib.EvenE6
open FusionMultiplicity
set_option maxHeartbeats 900000

abbrev Solution := rules.Recoupling ℂ
abbrev Two := Matrix Slot Slot ℂ
abbrev Six := Matrix (Fin 6) (Fin 6) ℂ

/-- Paths in the six-dimensional multiplicity space of the cube. -/
def path : Fin 6 → ChannelPath :=
  ![(0,0,0),(1,0,0),(2,0,0),(2,0,1),(2,1,0),(2,1,1)]

/-- Ten scalars, five two-dimensional blocks and one six-dimensional block.
In the names of the scalars, `y` is the invertible label 1 and `x` is 2. -/
@[ext] structure Coordinates where
  yyy : ℂ
  yyx : ℂ
  yxy : ℂ
  yxx₀ : ℂ
  yxx₁ : ℂ
  xyy : ℂ
  xyx₀ : ℂ
  xyx₁ : ℂ
  xxy₀ : ℂ
  xxy₁ : ℂ
  F : Two
  A : Two
  B : Two
  D : Two
  E : Two
  M : Six

def coordinates (R : Solution) : Coordinates where
  yyy := R.F 1 1 1 1 (0,0,0) (0,0,0)
  yyx := R.F 1 1 2 2 (0,0,0) (2,0,0)
  yxy := R.F 1 2 1 2 (2,0,0) (2,0,0)
  yxx₀ := R.F 1 2 2 0 (2,0,0) (1,0,0)
  yxx₁ := R.F 1 2 2 1 (2,0,0) (0,0,0)
  xyy := R.F 2 1 1 2 (2,0,0) (0,0,0)
  xyx₀ := R.F 2 1 2 0 (2,0,0) (2,0,0)
  xyx₁ := R.F 2 1 2 1 (2,0,0) (2,0,0)
  xxy₀ := R.F 2 2 1 0 (1,0,0) (2,0,0)
  xxy₁ := R.F 2 2 1 1 (0,0,0) (2,0,0)
  F i j := R.F 1 2 2 2 (2,0,i) (2,j,0)
  A i j := R.F 2 1 2 2 (2,0,i) (2,0,j)
  B i j := R.F 2 2 1 2 (2,i,0) (2,0,j)
  D i j := R.F 2 2 2 0 (2,i,0) (2,j,0)
  E i j := R.F 2 2 2 1 (2,i,0) (2,j,0)
  M i j := R.F 2 2 2 2 (path i) (path j)

namespace Coordinates

/-- A slot in the sparse description, with constants for forbidden and
unital entries. -/
inductive Entry
  | zero | one
  | yyy | yyx | yxy | yxx₀ | yxx₁ | xyy | xyx₀ | xyx₁ | xxy₀ | xxy₁
  | F (i j : Slot) | A (i j : Slot) | B (i j : Slot)
  | D (i j : Slot) | E (i j : Slot) | M (i j : Fin 6)
  deriving DecidableEq

def eval (s : Coordinates) : Entry → ℂ
  | .zero => 0 | .one => 1
  | .yyy => s.yyy | .yyx => s.yyx | .yxy => s.yxy
  | .yxx₀ => s.yxx₀ | .yxx₁ => s.yxx₁ | .xyy => s.xyy
  | .xyx₀ => s.xyx₀ | .xyx₁ => s.xyx₁ | .xxy₀ => s.xxy₀ | .xxy₁ => s.xxy₁
  | .F i j => s.F i j | .A i j => s.A i j | .B i j => s.B i j
  | .D i j => s.D i j | .E i j => s.E i j | .M i j => s.M i j

def pos (p : ChannelPath) : Fin 6 :=
  Fin.ofNat 6 (channelIndex p.1 p.2.1 p.2.2)

def block (a b c d : Label) (p q : ChannelPath) : Entry :=
  if a = 1 then
    if b = 1 then if c = 1 then .yyy else .yyx
    else if c = 1 then .yxy else
      if d = 0 then .yxx₀ else if d = 1 then .yxx₁ else .F p.2.2 q.2.1
  else if b = 1 then
    if c = 1 then .xyy else
      if d = 0 then .xyx₀ else if d = 1 then .xyx₁ else .A p.2.2 q.2.2
  else if c = 1 then
    if d = 0 then .xxy₀ else if d = 1 then .xxy₁ else .B p.2.1 q.2.2
  else if d = 0 then .D p.2.1 q.2.1 else if d = 1 then .E p.2.1 q.2.1
    else .M (pos p) (pos q)

def entry (a b c d : Label) (p q : ChannelPath) : Entry :=
  if rules.leftValid a b c d p then
    if a = 0 then if q = (d,p.2.2,0) then .one else .zero
    else if b = 0 then if q = (c,0,p.2.2) then .one else .zero
    else if c = 0 then if q = (b,0,p.2.1) then .one else .zero
    else if rules.rightValid a b c d q then block a b c d p q else .zero
  else .zero

private def Entry.channel : Entry → Option (Label × Label × Label × Label × ChannelPath × ChannelPath)
  | .zero | .one => none
  | .yyy => some (1,1,1,1,(0,0,0),(0,0,0))
  | .yyx => some (1,1,2,2,(0,0,0),(2,0,0))
  | .yxy => some (1,2,1,2,(2,0,0),(2,0,0))
  | .yxx₀ => some (1,2,2,0,(2,0,0),(1,0,0))
  | .yxx₁ => some (1,2,2,1,(2,0,0),(0,0,0))
  | .xyy => some (2,1,1,2,(2,0,0),(0,0,0))
  | .xyx₀ => some (2,1,2,0,(2,0,0),(2,0,0))
  | .xyx₁ => some (2,1,2,1,(2,0,0),(2,0,0))
  | .xxy₀ => some (2,2,1,0,(1,0,0),(2,0,0))
  | .xxy₁ => some (2,2,1,1,(0,0,0),(2,0,0))
  | .F i j => some (1,2,2,2,(2,0,i),(2,j,0))
  | .A i j => some (2,1,2,2,(2,0,i),(2,0,j))
  | .B i j => some (2,2,1,2,(2,i,0),(2,0,j))
  | .D i j => some (2,2,2,0,(2,i,0),(2,j,0))
  | .E i j => some (2,2,2,1,(2,i,0),(2,j,0))
  | .M i j => some (2,2,2,2,path i,path j)

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 300000 in
private theorem block_channel : ∀ (a b c d : Label) (p q : ChannelPath),
    a ≠ 0 → b ≠ 0 → c ≠ 0 → rules.leftValid a b c d p → rules.rightValid a b c d q →
    (block a b c d p q).channel = some (a,b,c,d,p,q) := by
  simp only [Prod.forall]
  decide +kernel

private theorem eval_channel (R : Solution) (v : Entry) (a b c d : Label) (p q : ChannelPath)
    (h : v.channel = some (a,b,c,d,p,q)) : (coordinates R).eval v = R.F a b c d p q := by
  cases v <;> simp only [Entry.channel] at h <;> cases h <;> rfl

/-- Reading any associator coefficient from the nontrivial blocks. -/
theorem eval_entry (R : Solution) (a b c d : Label) (p q : ChannelPath) :
    (coordinates R).eval (entry a b c d p q) = R.F a b c d p q := by
  unfold entry
  by_cases v : rules.leftValid a b c d p
  · rw [ite_eq_left v]
    obtain ⟨x,i,j⟩ := p
    by_cases ha : a = 0
    · rw [ite_eq_left ha]
      subst a
      change rules.leftValid rules.unit b c d (x,i,j) at v
      simp [Rules.leftValid,rules.unit_left] at v
      obtain ⟨⟨rfl,rfl⟩,hi⟩ := v
      refine Eq.trans ?_ ((PentagonCoordinates.normalized R).first b c d j hi q).symm
      change eval _ (if q = (d,j,rules.unitSlot) then _ else _) = _
      split <;> rfl
    rw [ite_eq_right ha]
    by_cases hb : b = 0
    · rw [ite_eq_left hb]
      subst b
      change rules.leftValid a rules.unit c d (x,i,j) at v
      simp [Rules.leftValid,rules.unit_right] at v
      obtain ⟨⟨rfl,rfl⟩,hi⟩ := v
      refine Eq.trans ?_ (R.triangle a c d j hi q).symm
      change eval _ (if q = (c,rules.unitSlot,j) then _ else _) = _
      split <;> rfl
    rw [ite_eq_right hb]
    by_cases hc : c = 0
    · rw [ite_eq_left hc]
      subst c
      change rules.leftValid a b rules.unit d (x,i,j) at v
      simp [Rules.leftValid,rules.unit_right] at v
      obtain ⟨hi,rfl,rfl⟩ := v
      refine Eq.trans ?_ (R.last_unit a b x i hi q).symm
      change eval _ (if q = (b,rules.unitSlot,i) then _ else _) = _
      split <;> rfl
    rw [ite_eq_right hc]
    split
    · exact eval_channel R _ _ _ _ _ _ _ (block_channel a b c d _ q ha hb hc v ‹_›)
    · exact (not_ne_iff.mp (fun z => ‹¬ _› (R.supportF _ _ _ _ _ _ z).2)).symm
  · rw [ite_eq_right v]
    exact (not_ne_iff.mp (fun z => v (R.supportF _ _ _ _ _ _ z).1)).symm

end Coordinates

theorem coordinates_injective : Function.Injective coordinates := by
  intro R S e
  apply FusionMultiplicity.Rules.Recoupling.ext
  intro a b c d
  ext p q
  change R.F a b c d p q = S.F a b c d p q
  rw [← Coordinates.eval_entry,← Coordinates.eval_entry S,e]

end CatLib.EvenE6
