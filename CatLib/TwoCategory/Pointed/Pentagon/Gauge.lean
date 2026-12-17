/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:46:00 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Pentagon.Comparison

/-! # Monoidal gauge maps and the four-coboundary

The coherence square compares the image of the source pentagon
with the target pentagon, using the comparison on all five edges.
The comparison on an outer edge is tensored with an identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed.Pentagon
open CategoryTheory
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {G : Type u} {H : Type w} {A : Type v} [Group G] [Group H] [CommGroup A]

namespace Comparison

variable {f : G →* H} (J : Comparison A f)

/-- The arrow from `((Fa * Fb) * Fc) * Fd` to `F(a * (b * (c * d)))`. -/
def quadRoute (A : Type v) (f : G →* H) (a b c d : G) :
    Arrow (⟨f a * f b * f c * f d⟩ : Vertex H A) ⟨f (a*(b*(c*d)))⟩ :=
  ⟨by simp only [map_mul, mul_assoc]⟩

/-- Compare two edges, then apply the image of the source pentagon. -/
def sourceSide (M : Model G A) (a b c d : G) :
    quadRoute A f a b c d ⟶ quadRoute A f a b c d :=
  let r := quadRoute A f a b c d
  (frame r (J.atTriple (a*b) c d)
    (show f a * f b * f c * f d = f (a*b) * f c * f d by rw [map_mul])
    (show f (a*b*(c*d)) = f (a*(b*(c*d))) by rw [mul_assoc]) ≫
  frame r (J.atTriple a b (c*d))
    (show f a * f b * f c * f d = f a * f b * f (c*d) by rw [map_mul,mul_assoc]) rfl) ≫
  frame r ((relabel A f).map₂ (face M.pentagon a b c d))
    (show f a * f b * f c * f d = f (a*b*c*d) by simp only [map_mul]) rfl

/-- Apply the target pentagon, then compare the three remaining edges. -/
def targetSide (N : Model H A) (a b c d : G) :
    quadRoute A f a b c d ⟶ quadRoute A f a b c d :=
  let r := quadRoute A f a b c d
  frame r (face N.pentagon (f a) (f b) (f c) (f d)) rfl
    (show f a * (f b * (f c * f d)) = f (a*(b*(c*d))) by simp only [map_mul]) ≫
  ((frame r (pairCell (𝟙 (𝟙 (⟨f a⟩ : Vertex H A))) (J.atTriple b c d))
    (show f a * f b * f c * f d = f a * (f b * f c * f d) by simp only [mul_assoc])
    (show f a * f (b*(c*d)) = f (a*(b*(c*d))) by rw [map_mul f a]) ≫
  frame r (J.atTriple a (b*c) d)
    (show f a * f b * f c * f d = f a * f (b*c) * f d by rw [map_mul,mul_assoc (f a)])
    (show f (a*((b*c)*d)) = f (a*(b*(c*d))) by rw [mul_assoc b])) ≫
  frame r (pairCell (J.atTriple a b c) (𝟙 (𝟙 (⟨f d⟩ : Vertex H A)))) rfl
    (show f (a*(b*c)) * f d = f (a*(b*(c*d))) by simp only [mul_assoc,map_mul]))

/-- Pentagon compatibility as equality of two pasted 2-cells in the target. -/
def Coherent (M : Model G A) (N : Model H A) : Prop :=
  ∀ a b c d, J.sourceSide M a b c d = J.targetSide N a b c d

/-- The comparison is coherent if and only if the source scalar equals
the pullback of the target scalar times the boundary of the comparison. -/
theorem coherent_iff (M : Model G A) (N : Model H A) :
    J.Coherent M N ↔ ∀ a b c d, M.scalar a b c d =
      N.scalar (f a) (f b) (f c) (f d) * fourCoboundary J.scalar a b c d := by
  unfold Coherent
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun c =>
    forall_congr' fun d => ?_
  let j := J.scalar
  change (j (a*b) c d * j a b (c*d) * M.scalar a b c d =
    N.scalar (f a) (f b) (f c) (f d) * ((1 * j b c d) * j a (b*c) d * (j a b c * 1))) ↔ _
  rw [one_mul, mul_one, fourCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq'']

end Comparison

/-- A strictly unital, scalar-preserving monoidal map lifting a given
degree homomorphism. The underlying pseudofunctor, its tensorator and
unit comparison are `relabel A f`, `tensorator A f` and `unitMap A f`. -/
@[ext] structure Gauge (M : Model G A) (N : Model H A) (f : G →* H) where
  iso : Comparison A f
  unital : iso.Unital
  coherent : iso.Coherent M N

namespace Gauge
variable {M : Model G A} {N : Model H A} {f : G →* H}

/-- Build a monoidal map from a normalized cochain satisfying the defect equation. -/
def ofCochain {j : G → G → G → A} (n : IsNormalizedAssociator j)
    (h : ∀ a b c d, M.scalar a b c d =
      N.scalar (f a) (f b) (f c) (f d) * fourCoboundary j a b c d) : Gauge M N f :=
  ⟨comparison f j, (Comparison.unital_iff _).mpr n, (Comparison.coherent_iff _ M N).mpr h⟩

variable (F : Gauge M N f)

theorem normalized : IsNormalizedAssociator F.iso.scalar :=
  (Comparison.unital_iff _).mp F.unital

theorem boundary (a b c d : G) : M.scalar a b c d =
    N.scalar (f a) (f b) (f c) (f d) * fourCoboundary F.iso.scalar a b c d :=
  (Comparison.coherent_iff _ M N).mp F.coherent a b c d

/-- The comparison is determined by its three-cochain of components. -/
theorem ext_scalar {X Y : Gauge M N f} (h : X.iso.scalar = Y.iso.scalar) : X = Y := by
  apply Gauge.ext
  rw [← Comparison.comparison_scalar X.iso, ← Comparison.comparison_scalar Y.iso, h]

/-- The identity map with all comparison components equal to one. -/
def identity (M : Model G A) : Gauge M M (MonoidHom.id G) :=
  ofCochain (j := fun _ _ _ => 1) ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩
    fun _ _ _ _ => by simp [fourCoboundary]

section Composition
variable {K : Type*} [Group K] {P : Model K A} {g : H →* K}

/-- The composite compares reassociation by pasting the first comparison
with the second one evaluated at the images of the degrees. -/
def comp (L : Gauge N P g) : Gauge M P (g.comp f) := by
  let j (a b c : G) := L.iso.scalar (f a) (f b) (f c)
  have nj : IsNormalizedAssociator j := L.normalized.comap f
  refine ofCochain (j := fun a b c => F.iso.scalar a b c * j a b c) ?_ ?_
  · constructor <;> intros <;> simp [F.normalized.left,F.normalized.middle,F.normalized.right,
      nj.left,nj.middle,nj.right]
  · intro a b c d
    rw [fourCoboundary_mul, F.boundary, L.boundary]
    have eq : fourCoboundary j a b c d =
        fourCoboundary L.iso.scalar (f a) (f b) (f c) (f d) := by
      simp only [j, fourCoboundary, map_mul]
    rw [eq, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply]
    ac_rfl

@[simp] theorem comp_scalar (L : Gauge N P g) (a b c : G) :
    (F.comp L).iso.scalar a b c =
      F.iso.scalar a b c * L.iso.scalar (f a) (f b) (f c) := rfl

end Composition

/-- Replace a degree map by an equal one. -/
def reindex {g : G →* H} (h : f = g) : Gauge M N g := h ▸ F

@[simp] theorem reindex_scalar {g : G →* H} (h : f = g) :
    (F.reindex h).iso.scalar = F.iso.scalar := by subst g; rfl

section Inverse
variable {e : G ≃* H} (E : Gauge M N e.toMonoidHom)

/-- Reverse a monoidal gauge along an inverse group isomorphism. -/
def inverse : Gauge N M e.symm.toMonoidHom := by
  let j (a b c : H) := E.iso.scalar (e.symm a) (e.symm b) (e.symm c)
  have nj : IsNormalizedAssociator j := E.normalized.comap e.symm.toMonoidHom
  refine ofCochain (j := fun a b c => (j a b c)⁻¹) ?_ ?_
  · constructor <;> intros <;> simp [nj.left,nj.middle,nj.right]
  · intro a b c d
    have h : fourCoboundary (fun a b c => (j a b c)⁻¹) a b c d =
        (fourCoboundary E.iso.scalar (e.symm a) (e.symm b) (e.symm c) (e.symm d))⁻¹ := by
      simp only [fourCoboundary, j, map_mul, div_eq_mul_inv, mul_inv, inv_inv]
    rw [h, E.boundary]
    simp

/-- The inverse cancels on the source, including all comparison components. -/
theorem comp_inverse :
    (E.comp E.inverse).reindex (show e.symm.toMonoidHom.comp e.toMonoidHom =
      MonoidHom.id G by ext a; exact e.symm_apply_apply a) = identity M := by
  apply ext_scalar
  rw [reindex_scalar]
  funext a b c
  change E.iso.scalar a b c *
    (E.iso.scalar (e.symm (e a)) (e.symm (e b)) (e.symm (e c)))⁻¹ = 1
  simp

/-- The inverse cancels on the target, including all comparison components. -/
theorem inverse_comp :
    (E.inverse.comp E).reindex (show e.toMonoidHom.comp e.symm.toMonoidHom =
      MonoidHom.id H by ext a; exact e.apply_symm_apply a) = identity N := by
  apply ext_scalar
  rw [reindex_scalar]
  funext a b c
  exact inv_mul_cancel (E.iso.scalar (e.symm a) (e.symm b) (e.symm c))

end Inverse

end Gauge

end CatLib.TwoCategory.Pointed.Pentagon
