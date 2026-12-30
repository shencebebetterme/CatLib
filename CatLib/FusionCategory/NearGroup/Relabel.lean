/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:40:44 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks
public import CatLib.FusionCategory.FusionMultiplicity.RelabelPullback

/-! # Permuting near-group labels and the repeated vertex slots -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I M G : Type} [DecidableEq I] [DecidableEq M] [AddCommGroup G]
    {N : Rules I M} (S : NearGroup N G) (f : G ≃+ G) (π : Equiv.Perm M)

/-- The extra point is the exceptional line. -/
def labels : Option G ≃ I := Equiv.ofBijective (fun i => i.elim S.star S.line) (by
  constructor
  · rintro (_|i) (_|j) hij
    · rfl
    · exact (S.star_ne j hij).elim
    · exact (S.ne i hij).elim
    · exact congrArg some (S.inj hij)
  · intro i
    rcases S.cover i with rfl|⟨g,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some g,rfl⟩)

/-- Automorphisms of the group fix the exceptional label. -/
def move : Equiv.Perm I :=
  S.labels.symm.trans ((Equiv.optionCongr f.toEquiv).trans S.labels)

theorem move_line (g : G) : S.move f (S.line g) = S.line (f g) := by
  simp only [move,Equiv.trans_apply]
  rw [show S.line g = S.labels (some g) from rfl,Equiv.symm_apply_apply]
  rfl

theorem move_star : S.move f S.star = S.star := by
  simp only [move,Equiv.trans_apply]
  rw [show S.star = S.labels none from rfl,Equiv.symm_apply_apply]
  rfl

/-- Only a vertex with all labels exceptional has a choice of slots. -/
def relabel : N.Relabel N where
  equiv := S.move f
  unit := by rw [← S.zero,S.move_line,map_zero]
  slots a b c := if a = S.star ∧ b = S.star ∧ c = S.star then π else Equiv.refl M
  allows a b c i := by
    apply Bool.eq_iff_iff.mpr
    rcases S.cover a with rfl|⟨a,rfl⟩ <;>
      rcases S.cover b with rfl|⟨b,rfl⟩ <;>
      rcases S.cover c with rfl|⟨c,rfl⟩ <;>
      simp [S.move_line,S.move_star,S.ne,S.star_ne,S.line_eq,S.gg,S.gx,S.xg,S.xxg,S.xxx,← map_add]

variable [Fintype I] [Fintype M] {k : Type} [Field k] (R : N.Recoupling k)

/-- Retain the same labelled fusion rules while reading symbols in the new order. -/
def permute : N.Recoupling k := (S.relabel f π).pullback R

set_option quotPrecheck false
local notation "T" => S.permute f π R

theorem permute_entry (a b c d x y : I) (i j l m : M) :
    (T).F a b c d (x,i,j) (y,l,m) = R.F (S.move f a) (S.move f b) (S.move f c)
      (S.move f d) (S.move f x,(S.relabel f π).slots a b x i,(S.relabel f π).slots x c d j)
      (S.move f y,(S.relabel f π).slots b c y l,(S.relabel f π).slots a y d m) := rfl

theorem permute_gXg (a b : G) : S.gXg (T) a b = S.gXg R (f a) (f b) := by
  simp [gXg,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_left (a : G) (i j : M) :
    S.left (T) a i j = S.left R (f a) (π i) (π j) := by
  simp [left,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_middle (a : G) (i j : M) :
    S.middle (T) a i j = S.middle R (f a) (π i) (π j) := by
  simp [middle,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_right (a : G) (i j : M) :
    S.right (T) a i j = S.right R (f a) (π i) (π j) := by
  simp [right,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_rotation (a : G) (i j : M) :
    S.rotation (T) a i j = S.rotation R (f a) (π i) (π j) := by
  simp [rotation,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_cup (a : G) (i j : M) :
    S.cup (T) a i j = S.cup R (f a) (π i) (π j) := by
  simp [cup,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_cap (a : G) (i j : M) :
    S.cap (T) a i j = S.cap R (f a) (π i) (π j) := by
  simp [cap,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_cross (a b : G) :
    S.cross (T) a b = S.cross R (f a) (f b) := by
  simp [cross,S.permute_entry,relabel,S.move_line,S.move_star,S.ne]

theorem permute_core (i j l m : M) :
    S.core (T) i j l m = S.core R (π i) (π j) (π l) (π m) := by
  simp [core,S.permute_entry,relabel,S.move_star]

theorem Normal.permute {R : N.Recoupling k} (h : S.Normal R) :
    S.Normal (S.permute f π R) := by
  constructor
  · intro a b c
    simpa [NearGroup.ggg,S.permute_entry,relabel,S.move_line,S.ne] using h.ggg (f a) (f b) (f c)
  · intro a b
    simpa [NearGroup.ggX,S.permute_entry,relabel,S.move_line,S.move_star,S.ne] using h.ggX (f a) (f b)
  · intro a b
    simpa [NearGroup.Xgg,S.permute_entry,relabel,S.move_line,S.move_star,S.ne] using h.Xgg (f a) (f b)
  · intro a b
    simpa [NearGroup.gXX,S.permute_entry,relabel,S.move_line,S.move_star,S.ne] using h.gXX (f a) (f b)
  · intro a b
    simpa [NearGroup.XXg,S.permute_entry,relabel,S.move_line,S.move_star,S.ne] using h.XXg (f a) (f b)

end CatLib.FusionMultiplicity.NearGroup
