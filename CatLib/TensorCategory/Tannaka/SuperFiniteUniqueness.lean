/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:33:33 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.RepresentedCoefficients
public import CatLib.TensorCategory.Tannaka.Uniqueness

/-! # Uniqueness for super fiber functors without a lift of parity

For a represented functor the mixed matrix coefficients form a finite
algebra with a pair of signs. A character gives an even monoidal
transformation, automatically invertible by rigidity. This covers the
uniqueness assertion of EGNO 9.11.5 for all finite abelian sources.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] [NeZero (2 : k)] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {F G : C ⥤ ModuleCat.{w} k}
  [F.Monoidal] [G.Monoidal] {z : TensorAut F} {t : TensorAut G}

namespace IsSuperFiberFunctor

/-- A representing object for one of the functors suffices. -/
theorem exists_evenIso_of_represented (hF : IsSuperFiberFunctor F z)
    (hG : IsSuperFiberFunctor G t) (r : Representative F) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X := by
  let := hG.linear
  let := hG.preservesFiniteLimits
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  let := hG.finite r.P
  let := r.mixed_nontrivial hG.toIsFiberFunctorBase
  let := r.mixedCoalgebra G
  let A := WithConv (Dual k (G.obj r.P))
  let i := WithConv.linearEquiv k (Dual k (G.obj r.P))
  have : Nontrivial A := i.symm.injective.nontrivial
  have : FiniteDimensional k A := i.symm.finiteDimensional
  obtain ⟨χ⟩ := ((r.coefficients G).signed hF hG).exists_character (k := k)
  obtain ⟨g,hg,hχ⟩ := character_groupLike χ
  let := r.isMonoidal_transform G hg
  let := isIso_of_monoidal (r.transform G g)
  refine ⟨asIso (r.transform G g), r.isMonoidal_transform G hg, fun X => ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let := hG.finite X
  apply (evalEquiv k (G.obj X)).injective
  apply LinearMap.ext
  intro φ
  have e := (r.coefficients G).character_even hF hG χ X x φ
  rw [hχ, hχ] at e
  exact e

/-- Two super fiber functors on a finite right rigid abelian category over
an algebraically closed field of characteristic different from two are
even tensor-isomorphic. The category need not be semisimple. -/
theorem exists_evenIso_of_finite [FiniteAbelianCategory k C]
    (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t) :
    ∃ e : F ≅ G, e.hom.IsMonoidal ∧ ∀ X,
      z.asIso.hom.hom.app X ≫ e.hom.app X = e.hom.app X ≫ t.asIso.hom.hom.app X := by
  obtain ⟨r⟩ := Representative.exists_of_fiber F hF.toIsFiberFunctorBase
  exact hF.exists_evenIso_of_represented hG r

end IsSuperFiberFunctor
end CatLib.Tannaka
