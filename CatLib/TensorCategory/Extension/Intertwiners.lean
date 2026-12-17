/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:11:21 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Transport
public import CatLib.TensorCategory.Extension.Unit
public import CatLib.TensorCategory.Extension.TwistedTwo

/-! # Comparing associative lifts on fixed action functors

Every multiplication system on a fixed family `T g` differs from a chosen
base by a two-cochain. Associativity is the two-cocycle condition. The
coboundary equation corresponds to an actual family of monoidal natural
isomorphisms respecting multiplication and the derived unit.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace BraidedAutEquivClass.Representatives.Comparisons
variable {k : Type*} [CommSemiring k] {C : Type*} [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]
  {G : Type*} [Group G] {ρ : G →* BraidedAutEquivClass k C}
  {R : Representatives ρ} {m n p : R.Comparisons}

/-- A change by a two-cochain preserves associativity exactly for two-cocycles. -/
theorem Related.associative_iff {j : G → G → TensorIdentityAut C}
    (h : m.Related n j) (hm : m.Associative) :
    n.Associative ↔ IsTwistedTwoCocycle (coefficients ρ) j := by
  rw [n.associative_iff]
  have eq (a b c : G) := h.defect_change a b c
  simp only [m.associative_iff.mp hm, one_mul] at eq
  constructor
  · intro hn a b c
    simpa only [hn, one_mul] using eq a b c
  · intro hj a b c
    have e := eq a b c
    rw [hj] at e
    exact mul_right_cancel ((mul_right_cancel e.symm).trans (one_mul _).symm)

/-- The ratio of two associative multiplication systems is a two-cocycle. -/
theorem Associative.ratio_cocycle (hm : m.Associative) (hn : n.Associative) :
    IsTwistedTwoCocycle (coefficients ρ) (m.ratio n) :=
  ((m.related_ratio n).associative_iff hm).mp hn

/-- The comparison two-cochain is uniquely determined by its components. -/
theorem Related.unique {j l : G → G → TensorIdentityAut C}
    (h : m.Related n j) (hl : m.Related n l) : j = l := by
  funext a b
  apply TensorIdentityAut.ext_of_equivalence (R.T (a*b)).equiv
  intro X
  exact (cancel_epi ((m.iso a b).hom.app X)).mp ((h a b X).symm.trans (hl a b X))

/-- The commuting square for the multiplication map of a lift. Each `u_g`
is a monoidal natural isomorphism of the actual functor `T g`. -/
def Multiplicative (n p : R.Comparisons) (u : R.Change R) : Prop :=
  ∀ a b X, (n.iso a b).hom.app X ≫ (u.iso (a*b)).hom.app X =
    (u.iso a).hom.app ((R.F b).obj X) ≫ (R.F a).map ((u.iso b).hom.app X) ≫ (p.iso a b).hom.app X

/-- Isomorphism of the comparison systems including the unit comparison. -/
def Isomorphic (n p : R.Comparisons) : Prop :=
  ∃ u : R.Change R, Multiplicative n p u ∧
    ∀ X, (u.iso 1).hom.app X ≫ p.unitIso.hom.app X = n.unitIso.hom.app X

variable {u : R.Change R}

theorem Multiplicative.cmp (h : Multiplicative n p u) (a b t : G) (e : a*b = t) (X : C) :
    n.cmp a b t e X ≫ (u.iso t).hom.app X =
      (u.iso a).hom.app ((R.F b).obj X) ≫ (R.F a).map ((u.iso b).hom.app X) ≫ p.cmp a b t e X := by
  subst t
  rw [cmp_rfl, cmp_rfl]
  exact h a b X

/-- For associative systems the unit square is forced by the multiplication square. -/
theorem Multiplicative.unit (h : Multiplicative n p u) (hn : n.Associative) (hp : p.Associative)
    (X : C) : (u.iso 1).hom.app X ≫ p.unitIso.hom.app X = n.unitIso.hom.app X := by
  have special (Y : C) : (u.iso 1).hom.app ((R.F 1).obj Y) ≫ p.unitIso.hom.app ((R.F 1).obj Y) =
      n.unitIso.hom.app ((R.F 1).obj Y) := by
    have eq := h.cmp 1 1 1 (one_mul 1) Y
    rw [hn.unit_left, hp.unit_left, p.unitIso.hom.naturality, Functor.id_map,
      ← Category.assoc] at eq
    exact (cancel_mono ((u.iso 1).hom.app Y)).mp eq.symm
  let w := (u.iso 1).hom ≫ p.unitIso.hom
  let f : (R.F 1).obj X ⟶ X := n.unitIso.hom.app X
  apply (cancel_epi ((R.F 1).map f)).mp
  change _ ≫ w.app X = _
  rw [w.naturality f, n.unitIso.hom.naturality f]
  exact congrArg (· ≫ (𝟭 C).map f) (special X)

/-- An intertwining square is the one-cochain equation on the ratios with
respect to `m`. This statement precedes the use of cohomology. -/
theorem multiplicative_iff (m n p : R.Comparisons) (u : R.Change R) (s : G → TensorIdentityAut C)
    (hs : ∀ a X, (u.iso a).hom.app X = (s a).app ((R.F a).obj X)) :
    Multiplicative n p u ↔ ∀ a b, m.ratio n a b * s (a*b) =
      m.ratio p a b * (coefficients ρ a (s b) * s a) := by
  have square (a b : G) (X : C) :
      (n.iso a b).hom.app X ≫ (u.iso (a*b)).hom.app X =
        (u.iso a).hom.app ((R.F b).obj X) ≫ (R.F a).map ((u.iso b).hom.app X) ≫ (p.iso a b).hom.app X ↔
      (m.ratio n a b * s (a*b)).app ((R.F (a*b)).obj X) =
        (m.ratio p a b * (coefficients ρ a (s b) * s a)).app ((R.F (a*b)).obj X) := by
    erw [hs, hs, hs, m.related_ratio n a b X, m.related_ratio p a b X,
      ← R.coefficients_app, Category.assoc,
      ← (coefficients ρ a (s b)).naturality_assoc ((m.iso a b).hom.app X),
      ← (s a).naturality_assoc ((m.iso a b).hom.app X), cancel_epi]
    rw [TensorIdentityAut.mul_app]
    exact iff_of_eq (congrArg (_ = ·) (Category.assoc _ _ _).symm)
  exact ⟨fun h a b => TensorIdentityAut.ext_of_equivalence (R.T (a*b)).equiv
      fun X => (square a b X).mp (h a b X),
    fun h a b X => (square a b X).mpr (congrArg (fun t => t.app ((R.F (a*b)).obj X)) (h a b))⟩

/-- Every monoidal natural change of comparison is induced by a one-cochain,
and conversely every such cochain between the two ratios defines an isomorphism. -/
theorem isomorphic_iff (m : R.Comparisons) (hn : n.Associative) (hp : p.Associative) :
    Isomorphic n p ↔ ∃ s : G → TensorIdentityAut C, ∀ a b,
      m.ratio n a b * s (a*b) = m.ratio p a b * (coefficients ρ a (s b) * s a) := by
  constructor
  · rintro ⟨u,h,_⟩
    let s g := TensorIdentityAut.ofEquivalence (R.T g).equiv (u.iso g)
    exact ⟨s, (multiplicative_iff m n p u s fun g X =>
      (TensorIdentityAut.ofEquivalence_app (R.T g).equiv (u.iso g) X).symm).mp h⟩
  · rintro ⟨s,hs⟩
    let u : R.Change R := { iso := fun g => post (R := R) g (s g) }
    have e (a : G) (X : C) : (u.iso a).hom.app X = (s a).app ((R.F a).obj X) := by
      change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
      rw [Category.id_comp, Category.comp_id]
      rfl
    have h := (multiplicative_iff m n p u s e).mpr hs
    exact ⟨u, h, h.unit hn hp⟩

end BraidedAutEquivClass.Representatives.Comparisons
end CatLib
