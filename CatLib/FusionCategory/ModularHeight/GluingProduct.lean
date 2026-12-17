/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:54:11 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.Center.IdentityAutTransport
public import CatLib.FusionCategory.Finiteness.Transformations
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Monodromy in a product with trivial first group of invertibles -/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {X M D : Model ℂ} (p : Product X M D)
    (hx : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))

/-- The inclusion of the right factor on invertible isomorphism classes. -/
def rightUnits : (Skeleton M.C)ˣ →* (Skeleton D.C)ˣ :=
  Units.map (Skeleton.monoidHom p.G)

theorem rightUnits_injective : Function.Injective p.rightUnits := by
  intro a b e
  let := p.gg.full
  let := p.gg.faithful
  have h : toSkeleton (p.G.obj ((fromSkeleton M.C).obj a.val)) =
      toSkeleton (p.G.obj ((fromSkeleton M.C).obj b.val)) := congrArg Units.val e
  obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  have v := toSkeleton_eq_toSkeleton_iff.mpr ⟨p.G.preimageIso i⟩
  rw [toSkeleton_fromSkeleton_obj, toSkeleton_fromSkeleton_obj] at v
  exact Units.ext v

include hx in
/-- If the first factor has no nonidentity invertible class, all invertibles
are supplied by the second factor. -/
theorem rightUnits_surjective : Function.Surjective p.rightUnits := by
  intro g
  let W := (fromSkeleton D.C).obj g.val
  have hw : IsTensorInvertible W := invertibleRepresentative g
  let := FusionCategory.simpleUnit (C := D.C) ℂ
  let := hw.simple
  let l := SimpleClass.of W
  obtain ⟨⟨i,j⟩,e⟩ := p.simplePairs.1.surjective l
  let a : l.rep ≅ p.F.obj i.rep ⊗ p.G.obj j.rep :=
    eqToIso (congrArg SimpleClass.rep e.symm) ≪≫ p.simplePairs.2 i j
  have dim := fusionFPDim_rep_of_invertible ℂ l (hw.of_iso (SimpleClass.repOfIso W).symm)
  rw [fusionFPDim_iso ℂ a, fusionFPDim_tensor,
    fusionFPDim_map ℂ p.F (fun U V => (Functor.Monoidal.μIso p.F U V).symm)
      (Functor.Monoidal.εIso p.F).symm,
    fusionFPDim_map ℂ p.G (fun U V => (Functor.Monoidal.μIso p.G U V).symm)
      (Functor.Monoidal.εIso p.G).symm] at dim
  have sq := congrArg (· ^ 2) dim
  rw [mul_pow, one_pow] at sq
  have l₁ := one_le_fusionFPDim_sq ℂ i
  have l₂ := one_le_fusionFPDim_sq ℂ j
  obtain ⟨a₁⟩ := hx i.rep (tensorInvertible_of_fusionFPDim_sq ℂ i
    (le_antisymm ((le_mul_of_one_le_right (sq_nonneg _) l₂).trans sq.le) l₁))
  have inv := tensorInvertible_of_fusionFPDim_sq ℂ j
    (le_antisymm ((le_mul_of_one_le_left (sq_nonneg _) l₁).trans sq.le) l₂)
  let u := p.F.mapIso a₁ ≪≫ (Functor.Monoidal.εIso p.F).symm
  let v : W ≅ p.G.obj j.rep :=
    (SimpleClass.repOfIso W).symm ≪≫ a ≪≫ whiskerRightIso u _ ≪≫ λ_ _
  refine ⟨((isTensorInvertible_iff_isUnit j.rep).mp inv).unit, Units.ext ?_⟩
  change toSkeleton (p.G.obj ((fromSkeleton M.C).obj (toSkeleton j.rep))) = g.val
  exact (toSkeleton_eq_toSkeleton_iff.mpr
    ⟨p.G.mapIso (fromSkeletonToSkeletonIso j.rep) ≪≫ v.symm⟩).trans
    (toSkeleton_fromSkeleton_obj _)

/-- The right invertible acts on a block by the character on its right side. -/
theorem rightUnits_app (g : (Skeleton M.C)ˣ) (U : X.C) (V : M.C) :
    (monodromyHom D.C (p.rightUnits g)).app (p.F.obj U ⊗ p.G.obj V) =
      p.F.obj U ◁ p.G.map ((monodromyHom M.C g).app V) := by
  let Z := (fromSkeleton M.C).obj g.val
  have hz : IsTensorInvertible Z := invertibleRepresentative g
  have aux : monodromyHom D.C (p.rightUnits g) = ofInvertible (hz.map p.G) := by
    apply ofInvertible_congr
    exact fromSkeletonToSkeletonIso _
  have left : (ofInvertible (hz.map p.G)).app (p.F.obj U) = 𝟙 _ := by
    let := (hz.map p.G).isEquivalence_tensorLeft
    apply (tensorLeft (p.G.obj Z)).map_injective
    rw [(tensorLeft _).map_id]
    exact (ofInvertible_spec (hz.map p.G) _).trans
      ((p.centralizer _).mp (p.G.obj_mem_essImage Z) U).symm
  rw [aux, app_tensor, left, id_tensorHom, ofInvertible_map_app]
  rfl

theorem rightUnits_scalar_iff (g : (Skeleton M.C)ˣ) (U : X.C) (V : M.C)
    (hu : ¬ IsZero U) (a : ℂ) :
    (monodromyHom D.C (p.rightUnits g)).app (p.F.obj U ⊗ p.G.obj V) =
      a • 𝟙 _ ↔ (monodromyHom M.C g).app V = a • 𝟙 _ := by
  let := p.ff.faithful
  let := p.gg.faithful
  have nz : ¬ IsZero (p.F.obj U) := by
    intro h
    apply hu
    apply (IsZero.iff_id_eq_zero U).mpr
    apply p.F.map_injective
    rw [p.F.map_id, p.F.map_zero]
    exact h.eq_of_src _ _
  let := faithful_tensorLeft_of_nonzero ℂ (p.F.obj U) nz
  rw [p.rightUnits_app, ← p.G.map_injective.eq_iff, p.G.map_smul, p.G.map_id]
  have e : (p.F.obj U) ◁ (a • 𝟙 (p.G.obj V)) = a • 𝟙 _ := by
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  rw [← e]
  exact (tensorLeft (p.F.obj U)).map_injective.eq_iff

end CatLib.Witt.Product
