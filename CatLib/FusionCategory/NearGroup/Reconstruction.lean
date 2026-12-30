/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:33:29 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.VacuumProducts
public import CatLib.FusionCategory.NearGroup.Cross

/-! # Reconstructing normalized recouplings from their blocks -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

variable {S R} {T : N.Recoupling k}

/-- A normalized near-group associator is determined by its mixed
bicharacter, its action matrices and the blocks of exceptional triples. -/
theorem Normal.ext (h : S.Normal R) (g : S.Normal T)
    (v : S.cross R 0 0 ≠ 0) (w : S.cross T 0 0 ≠ 0)
    (β : ∀ a b, S.gXg R a b = S.gXg T a b)
    (L : ∀ a, S.left R a = S.left T a)
    (P : ∀ a, S.middle R a = S.middle T a)
    (Q : ∀ a, S.right R a = S.right T a)
    (J : ∀ a, S.rotation R a = S.rotation T a)
    (U : ∀ a b, S.cross R a b = S.cross T a b)
    (V : ∀ a, S.cup R a = S.cup T a)
    (W : ∀ a, S.cap R a = S.cap T a)
    (Z : ∀ i j r l, S.core R i j r l = S.core T i j r l) : R = T := by
  apply Rules.Recoupling.ext
  intro a b c d
  ext ⟨⟨x,i,j⟩,t⟩ ⟨⟨y,r,l⟩,s⟩
  simp only [Rules.leftValid,Rules.rightValid,Bool.and_eq_true] at t s
  change R.F a b c d (x,i,j) (y,r,l) = T.F a b c d (x,i,j) (y,r,l)
  obtain ⟨ab,xd⟩ := t
  obtain ⟨bc,yd⟩ := s
  rcases S.cover a with rfl|⟨a,rfl⟩ <;>
    rcases S.cover b with rfl|⟨b,rfl⟩ <;>
    rcases S.cover c with rfl|⟨c,rfl⟩
  · rcases S.cover d with rfl|⟨d,rfl⟩
    · rcases S.cover x with rfl|⟨x,rfl⟩ <;> rcases S.cover y with rfl|⟨y,rfl⟩
      · exact Z i j r l
      · obtain rfl := (S.xxg ..).mp bc
        obtain rfl := ((S.xg ..).mp yd).2
        exact congrFun (congrFun (W y) i) j
      · obtain rfl := (S.xxg ..).mp ab
        obtain rfl := ((S.gx ..).mp xd).2
        exact congrFun (congrFun (V x) r) l
      · obtain rfl := (S.xxg ..).mp ab
        obtain rfl := ((S.gx ..).mp xd).2
        obtain rfl := (S.xxg ..).mp bc
        obtain rfl := ((S.xg ..).mp yd).2
        exact U x y
    · obtain rfl := S.xx_right d x j xd
      obtain rfl := S.xx_left d y l yd
      obtain rfl := (S.xxg ..).mp xd
      obtain rfl := (S.xxg ..).mp yd
      exact congrFun (congrFun (J d) i) r
  · obtain ⟨rfl,rfl⟩ := (S.xg ..).mp bc
    rcases S.cover d with rfl|⟨d,rfl⟩
    · obtain ⟨rfl,rfl⟩ := S.right_star c x j xd
      exact congrFun (congrFun (Q c) i) l
    · obtain ⟨rfl,rfl⟩ := S.right_line c d x j xd
      obtain rfl := (S.xxg ..).mp ab
      obtain rfl := (S.xxg ..).mp yd
      exact (h.XXg c d).trans (g.XXg c d).symm
  · obtain ⟨rfl,rfl⟩ := (S.xg ..).mp ab
    obtain ⟨rfl,rfl⟩ := (S.gx ..).mp bc
    rcases S.cover d with rfl|⟨d,rfl⟩
    · exact congrFun (congrFun (P b) j) l
    · obtain rfl := (S.xxg ..).mp xd
      obtain rfl := (S.xxg ..).mp yd
      exact (h.mixed v b d).trans ((β d b).trans (g.mixed w b d).symm)
  · obtain ⟨rfl,rfl⟩ := (S.xg ..).mp ab
    obtain ⟨rfl,rfl⟩ := (S.gg ..).mp bc
    obtain ⟨rfl,rfl⟩ := (S.xg ..).mp xd
    obtain rfl := ((S.xg ..).mp yd).2
    exact (h.Xgg b c).trans (g.Xgg b c).symm
  · obtain ⟨rfl,rfl⟩ := (S.gx ..).mp ab
    rcases S.cover d with rfl|⟨d,rfl⟩
    · obtain ⟨rfl,rfl⟩ := S.left_star a y l yd
      exact congrFun (congrFun (L a) j) r
    · obtain ⟨rfl,rfl⟩ := S.left_line a d y l yd
      obtain rfl := (S.xxg ..).mp xd
      obtain rfl := (S.xxg ..).mp bc
      exact (h.gXX a d).trans (g.gXX a d).symm
  · obtain ⟨rfl,rfl⟩ := (S.gx ..).mp ab
    obtain ⟨rfl,rfl⟩ := (S.xg ..).mp bc
    obtain ⟨rfl,rfl⟩ := (S.xg ..).mp xd
    obtain rfl := ((S.gx ..).mp yd).2
    exact β a c
  · obtain ⟨rfl,rfl⟩ := (S.gg ..).mp ab
    obtain ⟨rfl,rfl⟩ := (S.gx ..).mp bc
    obtain ⟨rfl,rfl⟩ := (S.gx ..).mp xd
    obtain rfl := ((S.gx ..).mp yd).2
    exact (h.ggX a b).trans (g.ggX a b).symm
  · obtain ⟨rfl,rfl⟩ := (S.gg ..).mp ab
    obtain ⟨rfl,rfl⟩ := (S.gg ..).mp bc
    obtain ⟨rfl,rfl⟩ := (S.gg ..).mp xd
    obtain rfl := ((S.gg ..).mp yd).2
    exact (h.ggg a b c).trans (g.ggg a b c).symm

end CatLib.FusionMultiplicity.NearGroup
