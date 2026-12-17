/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:43:37 +08:00
-/
module

public import CatLib.TensorCategory.Center.Dominance

/-! # The projective multiplicities of a central induction end (EGNO 7.16.5)

Use the projective presentations of §7.13 to evaluate the end on a test
projective. The sections of the cover maps are taken after applying the
source functor. In particular the simple objects need not be projective.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C]

section
variable [Abelian C] [Linear k C] [LocallyFinite k C] {D : Type*}
    [Category* D] [Abelian D] [Linear k D]

/-- Natural transformations out of an exact functor with projective values
are determined freely by one map per simple class, after a choice of lifts. -/
def SimpleProjectiveCovers.natTransEquiv (P : SimpleProjectiveCovers C) (split : IsSplit k C)
    (F G : C ⥤ D) [F.Linear k] [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Linear k] [G.Additive]
    (proj : ∀ i : SimpleClass C, Projective (F.obj i.rep)) :
    (F ⟶ G) ≃ₗ[k] (∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj (P.obj i)) := by
  let (i : SimpleClass C) : Epi (P.π i) := (P.isCover i).epi
  let j (i : SimpleClass C) := Projective.factorThru (𝟙 (F.obj i.rep)) (F.map (P.π i))
  have hj (i : SimpleClass C) : j i ≫ F.map (P.π i) = 𝟙 _ := Projective.factorThru_comp _ _
  let e : (F ⟶ G) →ₗ[k] (∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj (P.obj i)) :=
    { toFun α i := j i ≫ α.app (P.obj i)
      map_add' α β := by funext i; simp
      map_smul' c α := by funext i; simp }
  apply LinearEquiv.ofBijective e
  have u := P.existsUnique_natTrans k split F G j hj
  constructor
  · intro α β h
    exact (u (e α)).unique (fun _ => rfl) (congrFun h.symm)
  · intro h
    obtain ⟨α, hα⟩ := (u h).exists
    exact ⟨α, funext hα⟩

end

namespace CentralEnd
variable [FiniteMultitensorCategory k C] {I : C ⥤ Center C}

/-- The induction end represents the functor of natural transformations
linearly. This statement applies to every choice of right adjoint. -/
def inductionHomEquiv (adj : Center.forget C ⊣ I) (X V : C) :
    (X ⟶ (I.obj V).1) ≃ₗ[k] (tensorLeft X ⟶ tensorRight V) := by
  choose E ev bij using fun W : C => exists_end k W
  let P := ofBijective E ev bij
  let := inductionComparison_isIso P adj V
  let e : (I.obj V).1 ≅ E V := asIso (inductionComparison P adj V)
  let r : (X ⟶ E V) →ₗ[k] (tensorLeft X ⟶ tensorRight V) :=
    { toFun f := (tensoringLeft C).map f ≫ ev V
      map_add' f g := by ext; simp
      map_smul' a f := by ext; simp }
  exact (Linear.homCongr k (Iso.refl X) e).trans (LinearEquiv.ofBijective r (bij V X))

/-- Computing the end on a projective gives the projective-cover sum of
EGNO (7.53), with an arbitrary object V in place of the tensor unit. -/
theorem finrank_hom_induction [Fintype (SimpleClass C)] (P : SimpleProjectiveCovers C)
    (split : IsSplit k C) (adj : Center.forget C ⊣ I) (X V : C) [Projective X] :
    Module.finrank k (X ⟶ (I.obj V).1) =
      ∑ i : SimpleClass C, Module.finrank k (X ⊗ i.rep ⟶ P.obj i ⊗ V) := by
  let := (tensorLeftAdjunction X (Xᘁ)).isRightAdjoint
  let e := P.natTransEquiv k split (tensorLeft X) (tensorRight V)
    (fun i => projective_tensor_right X i.rep)
  rw [((inductionHomEquiv k adj X V).trans e).finrank_eq, Module.finrank_pi_fintype]
  rfl

end CentralEnd
end CatLib
