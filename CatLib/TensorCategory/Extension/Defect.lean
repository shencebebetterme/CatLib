/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:40:13 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Representatives

/-! # The associativity defect of pairwise comparison maps

The two paths from `T a ∘ T b ∘ T c` to `T (a*b*c)` are monoidal
isomorphisms. Their ratio is a unique tensor automorphism of the identity.
Our convention is `left = right ≫ ω(a,b,c)`.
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
  {R : Representatives ρ} (m : R.Comparisons)

/-- A comparison with an explicitly named target. The proof `h` only
transports indices, avoiding any dependence on a parenthesization. -/
def atProduct (a b t : G) (h : a*b = t) : R.F b ⋙ R.F a ≅ R.F t :=
  m.iso a b ≪≫ eqToIso (congrArg R.F h)

instance (a b t : G) (h : a*b = t) : (m.atProduct a b t h).hom.IsMonoidal := by
  subst t
  change ((m.iso a b).hom ≫ 𝟙 (R.F (a*b))).IsMonoidal
  infer_instance

/-- The comparison on one object, with the product index displayed. -/
abbrev cmp (a b t : G) (h : a*b = t) (X : C) : (R.F a).obj ((R.F b).obj X) ⟶ (R.F t).obj X :=
  (m.atProduct a b t h).hom.app X

@[simp] theorem cmp_rfl (a b : G) (X : C) :
    m.cmp a b (a*b) rfl X = (m.iso a b).hom.app X := Category.comp_id _

@[reassoc] theorem cmp_naturality (a b t : G) (h : a*b = t) {X Y : C} (f : X ⟶ Y) :
    (R.F a).map ((R.F b).map f) ≫ m.cmp a b t h Y =
      m.cmp a b t h X ≫ (R.F t).map f :=
  (m.atProduct a b t h).hom.naturality f

/-- Compose the first two factors of `T a ∘ T b ∘ T c` first. -/
def left (a b c : G) : R.F c ⋙ R.F b ⋙ R.F a ≅ R.F (a*(b*c)) :=
  Functor.isoWhiskerLeft (R.F c) (m.iso a b) ≪≫ m.atProduct (a*b) c _ (mul_assoc a b c)

instance (a b c : G) : (m.left a b c).hom.IsMonoidal :=
  inferInstanceAs ((Functor.whiskerLeft (R.F c) (m.iso a b).hom ≫
    (m.atProduct (a*b) c _ (mul_assoc a b c)).hom).IsMonoidal)

/-- Compose the last two factors of `T a ∘ T b ∘ T c` first. -/
def right (a b c : G) : R.F c ⋙ R.F b ⋙ R.F a ≅ R.F (a*(b*c)) :=
  (Functor.associator (R.F c) (R.F b) (R.F a)).symm ≪≫
    Functor.isoWhiskerRight (m.iso b c) (R.F a) ≪≫ m.iso a (b*c)

instance (a b c : G) : (m.right a b c).hom.IsMonoidal :=
  inferInstanceAs (((Functor.associator (R.F c) (R.F b) (R.F a)).inv ≫
    Functor.whiskerRight (m.iso b c).hom (R.F a) ≫ (m.iso a (b*c)).hom).IsMonoidal)

/-- The obstruction cochain `ω : G³ → Aut⊗(𝟭 C)`. -/
def defect (a b c : G) : TensorIdentityAut C :=
  TensorIdentityAut.difference (R.T (a*(b*c))).equiv (m.left a b c) (m.right a b c)

/-- The defining equation for the obstruction, with arbitrary names for the
intermediate and final products. -/
@[reassoc] theorem defect_eq (a b c : G) {ab bc t : G}
    (p : a*b = ab) (q : b*c = bc) (l : ab*c = t) (r : a*bc = t) (X : C) :
    m.cmp a b ab p ((R.F c).obj X) ≫ m.cmp ab c t l X =
      (R.F a).map (m.cmp b c bc q X) ≫ m.cmp a bc t r X ≫
        (m.defect a b c).app ((R.F t).obj X) := by
  subst ab bc
  cases r
  have h := TensorIdentityAut.difference_app (R.T (a*(b*c))).equiv
    (m.left a b c) (m.right a b c) X
  simp only [left, right, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Iso.symm_hom, Functor.associator_inv_app, Category.id_comp, Category.assoc] at h
  rw [cmp_rfl, cmp_rfl, cmp_rfl]
  exact h

/-- Associativity is equality of the two actual monoidal comparison maps. -/
def Associative : Prop := ∀ a b c, m.left a b c = m.right a b c

/-- A multiplication system is coherent exactly when every defect vanishes. -/
theorem associative_iff : m.Associative ↔ ∀ a b c, m.defect a b c = 1 := by
  constructor
  · intro h a b c
    apply TensorIdentityAut.ext_of_equivalence (R.T (a*(b*c))).equiv
    intro X
    have q := TensorIdentityAut.difference_app (R.T (a*(b*c))).equiv
      (m.left a b c) (m.right a b c) X
    apply (cancel_epi ((m.right a b c).hom.app X)).mp
    rw [TensorIdentityAut.one_app, Category.comp_id]
    exact q.symm.trans (congrArg (fun i => i.hom.app X) (h a b c))
  · intro h a b c
    apply Iso.ext
    ext X
    have q := TensorIdentityAut.difference_app (R.T (a*(b*c))).equiv
      (m.left a b c) (m.right a b c) X
    change _ = _ ≫ (m.defect a b c).app _ at q
    rwa [h, TensorIdentityAut.one_app, Category.comp_id] at q

end BraidedAutEquivClass.Representatives.Comparisons
end CatLib
