/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:05:17 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ExtendSimple
public import CatLib.CategoryTheory.Abelian.ProjectiveMonadic

/-! # Exact functors with projective values on the simples

Such a functor F is a coproduct of the projective probes
Hom(Pᵢ,−) ⊗ F(Sᵢ). The components come from lifting the identity
of F(Sᵢ) to F(Pᵢ). This computes the projective class even when the
simples of the source are not projective.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts
universe l v
variable {k : Type l} [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [LocallyFinite k M] [Abelian N] [Linear k N]
    (P : SimpleProjectiveCovers M) (F : RightExactLinearFunctor k M N)
    [PreservesFiniteLimits F.obj] (proj : ∀ i : SimpleClass M, Projective (F.obj.obj i.rep))

/-- The projective summands, grouped by simple class in the source. -/
def columns (i : SimpleClass M) : RightExactLinearFunctor k M N := by
  let := (P.isCover i).projective
  exact probe k (P.obj i) (F.obj.obj i.rep)

include proj in
theorem coproduct (split : IsSplit k M) :
    ∃ a : ∀ i, columns P F i ⟶ F, Nonempty (IsColimit (Cofan.mk F a)) := by
  let : F.obj.Linear k := F.property.2
  let : F.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  let : PreservesFiniteColimits F.obj := F.property.1
  let (i : SimpleClass M) : Projective (P.obj i) := (P.isCover i).projective
  let (i : SimpleClass M) : Epi (P.π i) := (P.isCover i).epi
  let j (i : SimpleClass M) := Projective.factorThru (𝟙 (F.obj.obj i.rep)) (F.obj.map (P.π i))
  have hj (i) : j i ≫ F.obj.map (P.π i) = 𝟙 _ := Projective.factorThru_comp _ _
  let a (i) : columns P F i ⟶ F := extend (F := F) (j i)
  have u (G : RightExactLinearFunctor k M N) (b : ∀ i, columns P F i ⟶ G) :
      ∃! f : F ⟶ G, ∀ i, a i ≫ f = b i := by
    let : G.obj.Linear k := G.property.2
    let : G.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ G.property.1
    let v (i) := yoneda k (P.obj i) (F.obj.obj i.rep) G (b i)
    obtain ⟨g,hg,uniq⟩ := P.existsUnique_natTrans k split F.obj G.obj j hj v
    have test (f : F ⟶ G) (i) : a i ≫ f = b i ↔ j i ≫ f.hom.app (P.obj i) = v i := by
      rw [← (yoneda k (P.obj i) (F.obj.obj i.rep) G).injective.eq_iff,yoneda_natural]
      change (column _ _ _ ≫ (extend (F := F) (j i)).hom.app _) ≫ _ = _ ↔ _
      rw [column_extend]
      rfl
    exact ⟨ObjectProperty.homMk g, fun i => (test _ i).mpr (hg i),
      fun f h => ObjectProperty.hom_ext _ (uniq f.hom fun i => (test f i).mp (h i))⟩
  refine ⟨a,⟨Cofan.IsColimit.mk _ (fun t => (u t.pt t.inj).choose) ?_ ?_⟩⟩
  · exact fun t => (u t.pt t.inj).choose_spec.left
  · exact fun t f h => (u t.pt t.inj).choose_spec.right f h

include P proj in
theorem projective_of_exact (split : IsSplit k M) : Projective F := by
  obtain ⟨a,⟨s⟩⟩ := coproduct P F proj split
  constructor
  intro G H f p ep
  have pr (i) : Projective (columns P F i) := by
    let := (P.isCover i).projective
    exact projective k (P.obj i) (F.obj.obj i.rep)
  let b (i) := Projective.factorThru (a i ≫ f) p
  let t := Cofan.mk G b
  refine ⟨s.desc t,?_⟩
  apply s.hom_ext
  rintro ⟨i⟩
  rw [s.fac_assoc]
  exact Projective.factorThru_comp (a i ≫ f) p

end CatLib.ProjectiveEvaluation
