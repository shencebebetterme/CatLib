/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:30:43 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Products
public import CatLib.FusionCategory.FusionMultiplicity.Category

/-! # Trivalent vertices in a multiplicity-free tensor product

For a single slot, every admissible summand of `L a ⊗ L b` has a canonical
inclusion and projection. The associator of a recoupling system expands in
the resulting basis of two-vertex composites.
-/

@[expose] public section

universe z
noncomputable section
open CategoryTheory MonoidalCategory
open CatLib.FusionChannels

namespace CatLib.FusionMultiplicity.Rules

variable {I : Type z} [Fintype I] [DecidableEq I] (N : Rules I Unit) (k : Type z) [Field k]

/-- Include the summand `L c` of `L a ⊗ L b`, or use the zero map if absent. -/
def vertex (a b c : I) : GradedVec.line k c ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k b) :=
  (homFromLine c _).symm (N.pure _ _ a b c () (lineOne a) (lineOne b))

@[simp] theorem vertex_generator (a b c : I) :
    component (N.vertex k a b c) c (lineOne c) =
      N.pure _ _ a b c () (lineOne a) (lineOne b) :=
  (homFromLine c _).apply_symm_apply _

/-- Project `L a ⊗ L b` to the summand in degree `c`. -/
def vertexProj (a b c : I) : N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ GradedVec.line k c :=
  hom fun d => N.desc _ _ d fun i j _ =>
    if hi : a = i then if hj : b = j then
      (LinearMap.proj ⟨hi⟩).smulRight ((LinearMap.proj ⟨hj⟩).smulRight (fun _ => (1 : k)))
    else 0 else 0

@[simp] theorem vertex_proj (a b c : I) (h : N.allows a b c ()) :
    N.vertex k a b c ≫ N.vertexProj k a b c = 𝟙 _ := by
  apply from_line_ext
  simp [vertexProj, h]
  funext i
  change (1 : k) * (1 * 1) = 1
  simp

theorem vertex_proj_off (a b c d : I) (h : c ≠ d) :
    N.vertex k a b c ≫ N.vertexProj k a b d = 0 := by
  apply from_line_ext
  exact @Subsingleton.elim _ (GradedVec.line_off k h.symm) _ _

theorem vertex_ne_zero (a b c : I) (h : N.allows a b c ()) : N.vertex k a b c ≠ 0 := by
  intro hz
  have he := N.vertex_proj k a b c h
  rw [hz, Limits.zero_comp] at he
  exact id_nonzero _ he.symm

theorem vertex_eq_zero (a b c : I) (h : ¬N.allows a b c ()) : N.vertex k a b c = 0 := by
  apply from_line_ext
  simp [pure, h]

namespace Recoupling

variable {k N} (A : N.Recoupling k)

/-- The simple object `L a` concentrated in degree `a`. -/
abbrev simpleLine (a : I) : A.Space := GradedVec.line k a

/-- The trivalent inclusion viewed in the monoidal category `A.Space`. -/
abbrev vertex (a b c : I) : A.simpleLine c ⟶ A.simpleLine a ⊗ A.simpleLine b :=
  N.vertex k a b c

/-- The trivalent projection viewed in the monoidal category `A.Space`. -/
abbrev vertexProj (a b c : I) : A.simpleLine a ⊗ A.simpleLine b ⟶ A.simpleLine c :=
  N.vertexProj k a b c

/-- The single-slot matrix entry `F^{abc}_d[p,q]`. -/
abbrev coeff (a b c d p q : I) := A.F a b c d (p, (), ()) (q, (), ())

/-- The actual associator sends the left tree through `p` to the sum of
right trees through `q` with coefficients `F^{abc}_d[p,q]`. -/
theorem vertex_assoc (a b c d p : I) :
    A.vertex p c d ≫ A.vertex a b p ▷ A.simpleLine c ≫
      (α_ (A.simpleLine a) (A.simpleLine b) (A.simpleLine c)).hom =
      ∑ q, A.coeff a b c d p q • (A.vertex a q d ≫ A.simpleLine a ◁ A.vertex b c q) := by
  change N.vertex k p c d ≫ N.tensorHom (N.vertex k a b p) (𝟙 _) ≫ assocHom A _ _ _ =
    ∑ q, A.coeff a b c d p q • (N.vertex k a q d ≫ N.tensorHom (𝟙 _) (N.vertex k b c q))
  apply (homFromLine d _).injective
  rw [map_sum]
  simp only [map_smul]
  have app {X : GradedVec k I} (f : GradedVec.line k d ⟶ X) :
      homFromLine d X f = component f d (lineOne d) := rfl
  simp [app, assocHom_pure, Path, Fintype.sum_prod_type, coeff]

/-- Projecting onto an admissible intermediate line recovers its tree
coefficient. The indexing can use any bijection of labels. -/
theorem right_coeff_unique {J : Type z} [Fintype J] (r : J ≃ I) (a b c d : I) (q : J)
    (hq : N.allows b c (r q) ()) (hd : N.allows a (r q) d ()) (s t : J → k)
    (h : ∑ j, s j • (A.vertex a (r j) d ≫ A.simpleLine a ◁ A.vertex b c (r j)) =
         ∑ j, t j • (A.vertex a (r j) d ≫ A.simpleLine a ◁ A.vertex b c (r j))) :
    s q = t q := by
  classical
  have cut (w : J → k) :
      (∑ j, w j • (A.vertex a (r j) d ≫ A.simpleLine a ◁ A.vertex b c (r j))) ≫
        A.simpleLine a ◁ A.vertexProj b c (r q) = w q • A.vertex a (r q) d := by
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← whiskerLeft_comp]
    rw [Finset.sum_eq_single q]
    · have eq : A.vertex b c (r q) ≫ A.vertexProj b c (r q) = 𝟙 _ :=
        N.vertex_proj k _ _ _ hq
      simp [eq]
    · intro j _ hj
      have eq : A.vertex b c (r j) ≫ A.vertexProj b c (r q) = 0 :=
        N.vertex_proj_off k _ _ _ _ (r.injective.ne hj)
      simp [eq]
    · simp
  apply smul_left_injective k (show A.vertex a (r q) d ≠ 0 from N.vertex_ne_zero k _ _ _ hd)
  dsimp only
  rw [← cut s, h, cut t]

end Recoupling
end CatLib.FusionMultiplicity.Rules
