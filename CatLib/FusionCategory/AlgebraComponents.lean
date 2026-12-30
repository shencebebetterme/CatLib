/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:20:34 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraBlocks
public import CatLib.FusionCategory.FactorProjection

/-! # Finite products of algebra objects

Suppose an algebra has a finite direct sum presentation with projections
that are unital algebra maps. Its maps to a connected algebra factor
through exactly one projection. When all factors are connected, this
determines the decomposition up to permutation and algebra isomorphism.

The projection argument generalizes Ce Shen's full-center calculation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonObj MonoidalPreadditive

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace AlgebraBlocks.Frame

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {I : Type*} [Fintype I] {A : Mon C} {V : I → Mon C}
    (F : Frame (fun i => (V i).X) A.X)
    (p : ∀ i, A ⟶ V i) (proj : ∀ i, F.proj i = (p i).hom)

/-- Each multiplicative projection exhibits an algebra block. -/
def algebraBlock (i : I) : AlgebraBlock (p i) where
  ι := F.inc i
  section_π := by rw [← proj i, F.same]
  projection := by
    apply F.ext_to
    intro j
    have d : F.inc i ≫ (p j).hom = F.inc i ≫ F.proj j := by rw [proj]
    simp only [Category.assoc, proj]
    rw [IsMonHom.mul_hom, ← Category.assoc, whiskerRight_comp_tensorHom,
      MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, d]
    by_cases h : i = j
    · subst j
      rw [F.same, Category.comp_id, Category.comp_id, MonObj.one_mul,
        leftUnitor_naturality]
    · rw [F.diff h, comp_zero, zero_whiskerRight, zero_comp, comp_zero, comp_zero, comp_zero]

end AlgebraBlocks.Frame

namespace AlgebraBlock
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A D : Mon C} {I : Type*} [Fintype I] {V : I → Mon C} {p : ∀ i, A ⟶ V i}
    (s : ∀ i, AlgebraBlock (p i))
    (total : ∑ i, (p i).hom ≫ (s i).ι = 𝟙 A.X)
    (orth : ∀ i j, i ≠ j → (s i).ι ≫ (p j).hom = 0)

include orth in
omit [Fintype I] in
/-- Distinct orthogonal blocks cannot both contribute to a connected target. -/
theorem overlap_unique (g : A ⟶ D) (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    {i j : I} (left : (s i).ι ≫ g.hom ≠ 0) (right : (s j).ι ≫ g.hom ≠ 0) : i = j := by
  by_contra h
  exact left (by rw [← factors k (s j) d right, ← Category.assoc, orth i j h, zero_comp])

/-- A map to a connected algebra consists of the choice of one factor
and a map from this factor. No commutativity assumption is needed. -/
def factorEquiv (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1) :
    (Σ i, V i ⟶ D) ≃ (A ⟶ D) := by
  refine Equiv.ofBijective (fun u => p u.1 ≫ u.2) ⟨?_, ?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    have w : (p i).hom ≫ u.hom = (p j).hom ≫ v.hom := congrArg Mon.Hom.hom h
    have e : i = j := by
      by_contra ne
      apply ne_zero_of_connected k u d
      rw [← Category.id_comp u.hom, ← (s i).section_π, Category.assoc, w,
        ← Category.assoc, orth i j ne, zero_comp]
    subst j
    have eq : u = v := by
      apply Mon.Hom.ext
      have h' := congrArg ((s i).ι ≫ ·) w
      simpa only [← Category.assoc, (s i).section_π, Category.id_comp] using h'
    rw [eq]
  · intro g
    obtain ⟨i, nz⟩ := exists_overlap k s total g d
    exact ⟨⟨i, descend k (s i) d nz⟩, Mon.Hom.ext (factors k (s i) d nz)⟩

@[simp] theorem factorEquiv_apply (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (i : I) (f : V i ⟶ D) :
    factorEquiv s total orth d ⟨i, f⟩ = p i ≫ f := rfl

variable {J : Type*} [Fintype J] {W : J → Mon C} {q : ∀ j, A ⟶ W j}
    (t : ∀ j, AlgebraBlock (q j))
    (sum : ∑ j, (q j).hom ≫ (t j).ι = 𝟙 A.X)
    (disj : ∀ i j, i ≠ j → (t i).ι ≫ (q j).hom = 0)

include total orth sum disj in
/-- Two decompositions into connected factors admit a matching which
identifies the projections as well as the factors. -/
theorem exists_matching
    (v : ∀ i, Module.finrank k (𝟙_ C ⟶ (V i).X) = 1)
    (w : ∀ j, Module.finrank k (𝟙_ C ⟶ (W j).X) = 1) :
    ∃ e : I ≃ J, ∀ i, ∃ u : V i ≅ W (e i), p i ≫ u.hom = q (e i) := by
  choose a ha using fun i => exists_overlap k t sum (p i) (v i)
  choose b hb using fun j => exists_overlap k s total (q j) (w j)
  have nz (i : I) := overlap_symm k (t (a i)) (s i) (v i) (ha i)
  let e : I ≃ J := {
    toFun := a
    invFun := b
    left_inv i := overlap_unique s orth _ (w (a i)) (hb _) (nz i)
    right_inv j := overlap_unique t disj _ (v (b j)) (ha _)
      (overlap_symm k (s (b j)) (t j) (w j) (hb j)) }
  refine ⟨e, fun i => ⟨overlapIso k (s i) (t (a i)) (v i) (w (a i)) (nz i), ?_⟩⟩
  exact Mon.Hom.ext (factors k (s i) (w (a i)) (nz i))

end AlgebraBlock
end CatLib
