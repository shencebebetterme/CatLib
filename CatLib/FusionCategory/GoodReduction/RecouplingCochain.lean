/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:34:18 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PentagonFamily
public import CatLib.FusionCategory.Deformation.RecouplingTangentVertex

/-! # Reading natural three-cochains in arbitrary fusion channels -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.DavydovYetter
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.FusionChannels CatLib.FusionMultiplicity.Rules
set_option backward.isDefEq.respectTransparency false

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M}
local notation "L" => GradedVec.line k

/-- An entry vanishes unless both paths are valid. -/
def Admissible {R : Type} [Zero R] (N : Rules I M) (F : Triple I M R) : Prop :=
  ∀ a b c d x y, F a b c d x y ≠ 0 → N.leftValid a b c d x ∧ N.rightValid a b c d y

variable (A : N.Recoupling k) (b : AssociatorCochain A.Space)

/-- A component in the underlying graded category. -/
abbrev transformation (X Y Z : GradedVec k I) : N.tensor (N.tensor X Y) Z ⟶ N.tensor X (N.tensor Y Z) :=
  b.atTriple X Y Z

/-- Matrix entries on simple objects. -/
def entries : Triple I M k := fun a d c f p q =>
  N.readRight a d c f q
    (component (transformation A b (L a) (L d) (L c)) f (N.leftPath a d c f p))

theorem admissible_entries : Admissible N (entries A b) := by
  intro a d c f p q h
  constructor
  · by_contra hn
    simp [entries,N.leftPath_zero hn] at h
  · by_contra hn
    simp [entries,N.readRight_zero hn] at h

/-- Naturality propagates the matrix formula from homogeneous lines to
arbitrary pure tensors. -/
theorem transformation_pure (X Y Z : GradedVec k I) (a d c f t : I) (i j : M)
    (x : Fiber X a) (y : Fiber Y d) (z : Fiber Z c) :
    component (transformation A b X Y Z) f (N.pure _ Z t c f j (N.pure X Y a d t i x y) z) =
      ∑ q : Path I M, entries A b a d c f (t,i,j) q •
        N.pure X _ a q.1 f q.2.2 x (N.pure Y Z d c q.1 q.2.1 y z) := by
  let g := (homFromLine a X).symm x
  let h := (homFromLine d Y).symm y
  let l := (homFromLine c Z).symm z
  have hg : component g a (lineOne a) = x := (homFromLine a X).apply_symm_apply _
  have hh : component h d (lineOne d) = y := (homFromLine d Y).apply_symm_apply _
  have hl : component l c (lineOne c) = z := (homFromLine c Z).apply_symm_apply _
  have e : N.tensorHom (N.tensorHom g h) l ≫ transformation A b X Y Z =
      transformation A b (L a) (L d) (L c) ≫ N.tensorHom g (N.tensorHom h l) := b.natural g h l
  have he := congrArg (fun m => component m f (N.leftPath a d c f (t,i,j))) e
  rw [component_comp, component_comp, N.expandRight a d c f (component _ _ _)] at he
  simpa only [entries, leftPath, rightPath, Rules.tensorHom_pure, hg, hh, hl,
    map_sum, _root_.map_smul] using he

/-- The dual of the right-associated fourfold vector. -/
def readFour (N : Rules I M) (a d c e f s t : I) (l m n : M) :
    Fiber (N.tensor (L a) (N.tensor (L d) (N.tensor (L c) (L e)))) f →ₗ[k] k :=
  N.slotCoord a t f n (lineCoord a) (N.readRight d c e t (s,l,m))

theorem readFour_pure (N : Rules I M) (a d c e f s t : I) (l m n : M)
    (hc : N.allows c e s l) (hd : N.allows d s t m) (ha : N.allows a t f n)
    (s' t' : I) (l' m' n' : M) :
    readFour (k := k) N a d c e f s t l m n
      (N.pure _ _ a t' f n' (lineOne a)
        (N.pure _ _ d s' t' m' (lineOne d) (N.pure _ _ c e s' l' (lineOne c) (lineOne e)))) =
      if s' = s then if l' = l then if m' = m then if t' = t then if n' = n then 1 else 0
      else 0 else 0 else 0 else 0 := by
  by_cases ht : t' = t
  · subst t'
    change N.slotCoord a t f n (lineCoord a) (N.readRight d c e t (s,l,m))
      (N.pure _ _ a t f n' (lineOne a) (N.rightPath d c e t (s',l',m'))) = _
    rw [N.slotCoord_pure, N.readRight_path]
    split_ifs <;> simp_all [Rules.rightValid]
  · simp [readFour,N.slotCoord_right_off ht,ht]

end CatLib.FusionMultiplicity.PentagonCoordinates
