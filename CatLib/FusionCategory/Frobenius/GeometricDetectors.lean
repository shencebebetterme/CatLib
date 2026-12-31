/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:09:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralDetectors
public import CatLib.FusionCategory.Frobenius.ProfiniteImages

/-! # Geometric finite quotients and their ramification bounds -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension

variable {J l Q : Type} [Field l] [Finite l] {P : NormalExtension (MvPolynomial J l)}
    {C : Constants P l} {D : MvPolynomial J l} (X : OpenChart C D)
    {H : Subgroup P.G} {m : ℕ} [Group Q]

structure Bounded (D : MvPolynomial J l) (H : Subgroup P.G) (m : ℕ)
    (π : C.degree.ker →* Q) : Prop where
  onto : Surjective π
  op : IsOpen (π.ker : Set C.degree.ker)
  unram : ∀ g : C.degree.ker, g.val ∈ P.inertia D → π g = 1
  curves : ∀ g : C.degree.ker, g.val ∈ P.curveInertia D → g.val ∈ H → π g ^ m = 1

def geometric : C.degree.ker →* X.B :=
  (X.π.comp C.degree.ker.subtype).codRestrict X.d.ker (fun g =>
    (X.degree _).trans (show C.degree g.val = 1 from g.property))

theorem surj : Surjective (geometric X) := by
  intro x
  obtain ⟨g,h⟩ := X.onto (X.i x)
  have m : C.degree g = 1 := (X.degree g).symm.trans
    ((congrArg X.d h).trans (show X.d (X.i x) = 1 from x.property))
  exact ⟨⟨g,m⟩,Subtype.ext h⟩

def finiteMap (N : OpenNormalSubgroup (X.quotient H m)) :
    C.degree.ker →* Images.Part N :=
  (Images.project N).comp ((X.s H m).comp (geometric X))

theorem bounded (N : OpenNormalSubgroup (X.quotient H m)) :
    Bounded D H m (finiteMap X N) := by
  have c : Continuous (geometric X) :=
    (X.cont.comp continuous_subtype_val).subtype_mk _
  have u := (X.continuous_s H m).comp c
  refine ⟨(Images.projects N).comp ((X.onto_s H m).comp (surj X)),?_,?_,?_⟩
  · have e : ((finiteMap X N).ker : Set C.degree.ker) =
        (X.s H m ∘ geometric X) ⁻¹' N := by
      ext
      exact QuotientGroup.eq_one_iff _
    rw [e]
    exact N.isOpen.preimage u
  · intro g mg
    have e : geometric X g = 1 := Subtype.ext (X.unramified _ mg)
    rw [finiteMap,MonoidHom.comp_apply,MonoidHom.comp_apply,e,map_one,map_one]
  intro g mg hg
  have b : geometric X g ∈ X.loops H := ⟨_,mg,hg,rfl⟩
  rw [finiteMap,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_pow,← map_pow,
    X.kills H m _ b,map_one]

variable [IsIntegrallyClosed (MvPolynomial J l)]
    {A : Constants (generic (MvPolynomial J l)) l}
    {I : Subgroup (Deck (MvPolynomial J l))} {π : A.degree.ker →* Q}

theorem Bounded.detects [Finite Q] (a : Bounded D I m π) :
    ∃ T : Set (generic (MvPolynomial J l)).S, Detects π T :=
  exists_finite (isClosed_eq A.continuous_degree continuous_const) a.op a.onto

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
