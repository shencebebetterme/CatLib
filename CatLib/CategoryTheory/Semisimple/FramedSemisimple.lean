/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:57:31 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FramedSums
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Split semisimplicity of the descended category -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple.Framed
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type*} [Field k] [CharZero k] (K : IntermediateField ℚ k)
    (C : Type*) [Category* C] [Abelian C] [Linear k C]

/-- The framed simple representatives are orthogonal Schur generators.
All scalar endomorphisms already come from the smaller field. -/
def generators : SchurGenerators K (SimpleClass C) (Framed K C) where
  obj := simple K C
  scalars i := by
    constructor
    · intro a b e
      have ne : 𝟙 i.rep ≠ 0 := id_nonzero _
      have ed := congrArg (fun v : End (simple K C i) => v.asHom.val) e
      exact Subtype.ext ((smul_left_injective k ne) ed)
    · intro f
      have hf : ScalarOver K (show i.rep ⟶ i.rep from f.asHom.val) := by
        have h := AlgebraicFrame.DefinedOver.entry (A := (simple K C i).frame)
          (B := (simple K C i).frame) (K := K) f.asHom.property () ()
        simpa [simple,AlgebraicFrame.simple] using h
      rcases hf with h | ⟨_,a,ha,h⟩
      · exact ⟨0, by rw [map_zero]; exact End.ext (Subtype.ext h.symm)⟩
      · exact ⟨⟨a,ha⟩, End.ext (Subtype.ext h.symm)⟩
  orthogonal := by
    intro i j hij f
    apply Subtype.ext
    by_contra hn
    let φ : i.rep ⟶ j.rep := f.val
    let := isIso_of_hom_simple (show φ ≠ 0 from hn)
    exact hij (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso φ⟩)
  generate A := by
    let e := (Fintype.equivFin A.frame.index).symm
    let t i := A.frame.label (e i)
    let p (i) : A ⟶ simple K C (t i) := ⟨_,A.rational.projection (e i)⟩
    let q (i) : simple K C (t i) ⟶ A := ⟨_,A.rational.inclusion (e i)⟩
    refine ⟨_,t,p,q,?_⟩
    apply (forget K C).map_injective
    rw [Functor.map_sum]
    exact (Equiv.sum_comp e (fun i => A.frame.π i ≫ A.frame.ι i)).trans A.frame.total

variable {C K}

/-- Use a smaller indexing type for the simple classes. -/
def reindex {k : Type*} [Field k] {I J : Type*} {H : Type*} [Category* H] [Preadditive H] [Linear k H]
    (d : SchurGenerators k I H) (e : J ≃ I) : SchurGenerators k J H where
  obj j := d.obj (e j)
  scalars j := d.scalars (e j)
  orthogonal ne := d.orthogonal (fun h => ne (e.injective h))
  generate X := by
    obtain ⟨n,a,p,q,t⟩ := d.generate X
    let u (i : Fin n) := eqToIso (congrArg d.obj (e.apply_symm_apply (a i)))
    refine ⟨n,e.symm ∘ a,fun i => p i ≫ (u i).inv,fun i => (u i).hom ≫ q i,?_⟩
    simpa only [Category.assoc,Iso.inv_hom_id_assoc] using t

universe u
variable {k : Type u} [Field k] [CharZero k] (K : IntermediateField ℚ k)
    (C : Type (u+1)) [Category.{u} C] [Abelian C] [Linear k C] [Finite (SimpleClass C)]

/-- The additive envelope adds no objects up to isomorphism, since frames
already admit finite biproducts. -/
def gradedEquivalence :
    Framed K C ≌ GradedVec K (Shrink.{u} (SimpleClass C)) :=
  (Mat_.equivalenceSelfOfHasFiniteBiproducts (Framed K C)).symm.trans
    (reindex (generators K C) (equivShrink.{u} (SimpleClass C)).symm).gradedEquivalence

instance gradedAdditive : (gradedEquivalence K C).functor.Additive := by
  unfold gradedEquivalence
  let e := (equivShrink.{u} (SimpleClass C)).symm
  exact inferInstanceAs ((Mat_.embedding (Framed K C)) ⋙
    (reindex (generators K C) e).gradedEquivalence.functor).Additive

instance gradedLinear : (gradedEquivalence K C).functor.Linear K := by
  unfold gradedEquivalence
  let e := (equivShrink.{u} (SimpleClass C)).symm
  exact inferInstanceAs (((Mat_.embedding (Framed K C)) ⋙
    (reindex (generators K C) e).gradedEquivalence.functor).Linear K)

instance abelian : Abelian (Framed K C) :=
  abelianOfEquivalence (gradedEquivalence K C).functor

instance finiteAbelian : FiniteAbelianCategory K (Framed K C) := by
  have : Finite (Shrink.{u} (SimpleClass C)) :=
    Finite.of_equiv _ (equivShrink.{u} (SimpleClass C))
  exact FiniteAbelianCategory.ofLinearEquivalence K (gradedEquivalence K C)

theorem semisimple : ∀ X : Framed K C, IsFiniteSemisimple X :=
  isFiniteSemisimple_of_equivalence (gradedEquivalence K C) (GradedVec.semisimple K)

end CatLib.Semisimple.Framed
