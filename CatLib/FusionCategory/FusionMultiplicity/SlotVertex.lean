/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:30:43 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Products
public import CatLib.FusionCategory.FusionMultiplicity.Category

/-! # Trivalent vertices with arbitrary multiplicities

For an admissible slot, the canonical line injection and projection
split the corresponding summand. Two such injections give the two
bases in which the associator has the specified recoupling matrix.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.FusionChannels
namespace CatLib.FusionMultiplicity.Rules

universe z
variable {I : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type z) [Field k]

def slotVertex (a b c : I) (r : M) :
    GradedVec.line k c ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k b) :=
  (homFromLine c _).symm (N.pure _ _ a b c r (lineOne a) (lineOne b))

@[simp] theorem slotVertex_generator (a b c : I) (r : M) :
    component (N.slotVertex k a b c r) c (lineOne c) =
      N.pure _ _ a b c r (lineOne a) (lineOne b) :=
  (homFromLine c _).apply_symm_apply _

def slotProjection (a b c : I) (r : M) :
    N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ GradedVec.line k c :=
  hom fun d => N.desc _ _ d fun i j t =>
    if hi : a = i then if hj : b = j then if t = r then
      (LinearMap.proj ⟨hi⟩).smulRight ((LinearMap.proj ⟨hj⟩).smulRight (fun _ => (1 : k)))
    else 0 else 0 else 0

@[simp] theorem slotVertex_projection (a b c : I) (r : M) (h : N.allows a b c r) :
    N.slotVertex k a b c r ≫ N.slotProjection k a b c r = 𝟙 _ := by
  apply from_line_ext
  simp [slotProjection,h]
  funext i
  change (1 : k) * (1 * 1) = 1
  simp

theorem slotVertex_ne_zero (a b c : I) (r : M) (h : N.allows a b c r) :
    N.slotVertex k a b c r ≠ 0 := by
  intro hz
  have he := N.slotVertex_projection k a b c r h
  rw [hz,Limits.zero_comp] at he
  exact id_nonzero _ he.symm

theorem slotVertex_eq_zero (a b c : I) (r : M) (h : ¬ N.allows a b c r) :
    N.slotVertex k a b c r = 0 := by
  apply from_line_ext
  simp [pure,h]

namespace Recoupling
variable {k N} (A : N.Recoupling k)

/-- The simple homogeneous line with the given label. -/
abbrev simpleLine (a : I) : A.Space := GradedVec.line k a

abbrev slotVertex (a b c : I) (i : M) : A.simpleLine c ⟶ A.simpleLine a ⊗ A.simpleLine b :=
  N.slotVertex k a b c i

theorem slotVertex_assoc (a b c d p : I) (i j : M) :
    A.slotVertex p c d j ≫ A.slotVertex a b p i ▷ A.simpleLine c ≫
      (α_ (A.simpleLine a) (A.simpleLine b) (A.simpleLine c)).hom =
      ∑ q : Path I M, A.F a b c d (p,i,j) q •
        (A.slotVertex a q.1 d q.2.2 ≫ A.simpleLine a ◁ A.slotVertex b c q.1 q.2.1) := by
  change N.slotVertex k p c d j ≫ N.tensorHom (N.slotVertex k a b p i) (𝟙 _) ≫ assocHom A _ _ _ =
    ∑ q : Path I M, A.F a b c d (p,i,j) q • (N.slotVertex k a q.1 d q.2.2 ≫
      N.tensorHom (𝟙 _) (N.slotVertex k b c q.1 q.2.1))
  apply (homFromLine d _).injective
  rw [map_sum]
  simp only [map_smul]
  have app {X : GradedVec k I} (f : GradedVec.line k d ⟶ X) :
      homFromLine d X f = component f d (lineOne d) := rfl
  simp [app,assocHom_pure]

end Recoupling
end CatLib.FusionMultiplicity.Rules
